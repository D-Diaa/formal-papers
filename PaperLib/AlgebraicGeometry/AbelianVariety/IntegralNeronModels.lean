/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.RationalPoints
public import PaperLib.AlgebraicGeometry.Curves.ArithmeticCurve.GoodReduction
public import PaperLib.AlgebraicGeometry.Scheme.Group.Differential.Invariant
public import PaperLib.AlgebraicGeometry.GroupScheme.IdentityComponent.Construction
public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.EllipticCurve.FaltingsMordell.Shafarevich
public import PaperLib.NumberTheory.EllipticCurve.FaltingsMordell.TateIsogeny
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Scheme
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank

import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import PaperLib.AlgebraicGeometry.GroupScheme.IdentityComponent.UniversalProperty
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
import TauCeti.AlgebraicGeometry.IdealSheaf.Section

/-!
# Integral and Néron Models over Dedekind Rings, Component Groups, and Néron–Ogg–Shafarevich

This module develops flat, regular, proper, and smooth integral models of schemes over commutative
domains and Dedekind rings, special-fiber reduction modulo prime ideals, good and semistable
reduction, and the scheme-theoretic theory of Néron models of abelian varieties over Dedekind
domains (Néron 1964; Bosch–Lütkebohmert–Raynaud 1990), including the Néron mapping property,
functoriality, uniqueness, Hodge bundles, component groups, Tamagawa numbers, and the
Néron–Ogg–Shafarevich criterion (Serre–Tate 1968).

## Main definitions

* `PaperLib.AlgebraicGeometry.IsIntegralModel`, `IsProperIntegralModel`,
  `IsSeparatedIntegralModel`, `IsRegularIntegralModel`, `IsSmoothIntegralModel`,
  `HasGoodIntegralReductionAt`, `HasSemistableCurveReduction`, `IsSemiAbelianScheme`.
* `PaperLib.GroupScheme.hodgeBundle`, `specialFiberGrp`, `specialFiberIdentityComponent`,
  `componentGroup`, `tamagawaNumber`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.HasGoodReductionAtPrime`, `HasNeronMappingProperty`,
  `IsNeronModel`, `HasSemistableReduction`, `neronModel`, `neronHodgeBundle`.
* `PaperLib.ValuationSubring.DominatesDVR`.

## Main results

* `PaperLib.AlgebraicGeometry.AbelianVariety.HasNeronMappingProperty.mapGrpHom`, `uniqueIso`,
  `integralPointsAddEquiv`, `trivial`, `prod`, and `not_surjective_affineLine_integralSections_int`
  (proved under standard Lean axioms).
* `PaperLib.AlgebraicGeometry.AbelianVariety.exists_neronModel` and `neron_ogg_shafarevich`
  (`megatheorem` pillars), with `unramified_tate_iff_of_prime_ne_char`,
  `neron_ogg_shafarevich_trivial`, and `PaperLib.ValuationSubring.exists_dominatesDVR`.

## References

* A. Néron, *Modèles minimaux des variétés abéliennes sur les corps locaux et globaux*,
  Publ. Math. IHÉS 21 (1964), 5–128, doi:10.1007/BF02684271.
* J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. (2) 88 (1968),
  492–517, doi:10.2307/1970722.
* S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Ergeb. Math. Grenzgeb. 21,
  Springer, 1990, doi:10.1007/978-3-642-51438-8.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Univ. Press, 2002,
  ISBN 978-0-19-850284-5.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open scoped CategoryTheory.Obj

universe u

private local instance instMonoidalOverPullbackInm {X Y : Scheme.{u}}
    (f : X ⟶ Y) : (Over.pullback f).Monoidal :=
  Over.instBraidedPullback.toMonoidal

namespace PaperLib

/-! ### 1. Integral models and special-fiber reduction over commutative and Dedekind rings -/

namespace AlgebraicGeometry

section IntegralModelDefs

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]
variable {X : Scheme.{u}}

/-- An `R`-scheme `𝓜 : Over (Spec R)` is a flat finitely presented **integral model** of a
`K`-scheme `toK : X ⟶ Spec K` relative to `R → K` (in particular, over `𝓞_K`, a Dedekind domain,
or a discrete valuation ring) if `𝓜.hom : 𝓜.left ⟶ Spec R` is flat, locally of finite presentation,
quasi-compact, and quasi-separated, and its generic fiber `𝓜 ×_{Spec R} Spec K` is isomorphic over
`Spec K` to `X`. -/
@[expose] def IsIntegralModel (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R))) : Prop :=
  Flat 𝓜.hom ∧ LocallyOfFinitePresentation 𝓜.hom ∧ QuasiCompact 𝓜.hom ∧ QuasiSeparated 𝓜.hom ∧
    Nonempty (TauCeti.genericFiber R K 𝓜.hom ≅ Over.mk toK)

/-- Definitional unfolding of `AlgebraicGeometry.IsIntegralModel`. -/
theorem isIntegralModel_def (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R))) :
    IsIntegralModel R K toK 𝓜 = (Flat 𝓜.hom ∧ LocallyOfFinitePresentation 𝓜.hom ∧
      QuasiCompact 𝓜.hom ∧ QuasiSeparated 𝓜.hom ∧
      Nonempty (TauCeti.genericFiber R K 𝓜.hom ≅ Over.mk toK)) := by rfl

/-- Logical characterization of `AlgebraicGeometry.IsIntegralModel`. -/
@[grind =] theorem isIntegralModel_iff (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R))) :
    IsIntegralModel R K toK 𝓜 ↔ Flat 𝓜.hom ∧ LocallyOfFinitePresentation 𝓜.hom ∧
      QuasiCompact 𝓜.hom ∧ QuasiSeparated 𝓜.hom ∧
      Nonempty (TauCeti.genericFiber R K 𝓜.hom ≅ Over.mk toK) := Iff.rfl

/-- Proper integral model over `Spec R`. -/
@[expose] def IsProperIntegralModel (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R))) : Prop :=
  IsIntegralModel R K toK 𝓜 ∧ IsProper 𝓜.hom

@[grind =] theorem isProperIntegralModel_iff (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R))) :
    IsProperIntegralModel R K toK 𝓜 ↔ IsIntegralModel R K toK 𝓜 ∧ IsProper 𝓜.hom := Iff.rfl

/-- Separated integral model over `Spec R`. -/
@[expose] def IsSeparatedIntegralModel (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R))) :
    Prop := IsIntegralModel R K toK 𝓜 ∧ IsSeparated 𝓜.hom

@[grind =] theorem isSeparatedIntegralModel_iff (toK : X ⟶ Spec (.of K))
    (𝓜 : Over (Spec (.of R))) :
    IsSeparatedIntegralModel R K toK 𝓜 ↔ IsIntegralModel R K toK 𝓜 ∧ IsSeparated 𝓜.hom := Iff.rfl

/-- Regular integral model over `Spec R` (regular local rings at all points of `𝓜.left`). -/
@[expose] def IsRegularIntegralModel (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R))) : Prop :=
  IsIntegralModel R K toK 𝓜 ∧ TauCeti.AlgebraicGeometry.IsRegular 𝓜.left

theorem isRegularIntegralModel_def (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R))) :
    IsRegularIntegralModel R K toK 𝓜 =
      (IsIntegralModel R K toK 𝓜 ∧ TauCeti.AlgebraicGeometry.IsRegular 𝓜.left) := rfl

@[grind =] theorem isRegularIntegralModel_iff (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R))) :
    IsRegularIntegralModel R K toK 𝓜 ↔
      IsIntegralModel R K toK 𝓜 ∧ TauCeti.AlgebraicGeometry.IsRegular 𝓜.left := Iff.rfl

/-- Smooth integral model over `Spec R`. -/
@[expose] def IsSmoothIntegralModel (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R))) : Prop :=
  IsIntegralModel R K toK 𝓜 ∧ Smooth 𝓜.hom

theorem isSmoothIntegralModel_def (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R))) :
    IsSmoothIntegralModel R K toK 𝓜 = (IsIntegralModel R K toK 𝓜 ∧ Smooth 𝓜.hom) := by rfl

@[grind =] theorem isSmoothIntegralModel_iff (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R))) :
    IsSmoothIntegralModel R K toK 𝓜 ↔ IsIntegralModel R K toK 𝓜 ∧ Smooth 𝓜.hom := Iff.rfl

end IntegralModelDefs

section DVRBridge

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}} {toK : X ⟶ Spec (.of K)}

/-- Underlying `Over (Spec R)` object of a local valuation model `TauCeti.Model R K X toK`. -/
@[expose] def dvrModelToOver (M : TauCeti.Model R K X toK) : Over (Spec (.of R)) := Over.mk M.toBase

theorem isIntegralModel_dvrModelToOver (M : TauCeti.Model R K X toK) :
    IsIntegralModel R K toK (dvrModelToOver M) :=
  ⟨M.flat, M.locallyOfFinitePresentation, M.quasiCompact, M.quasiSeparated, ⟨M.genericFiberIso⟩⟩

/-- Conversion of `IsIntegralModel` over a DVR to `TauCeti.Model`. -/
@[expose] def IsIntegralModel.toDVRModel {𝓜 : Over (Spec (.of R))}
    (h𝓜 : IsIntegralModel R K toK 𝓜) : TauCeti.Model R K X toK :=
  ⟨𝓜.left, 𝓜.hom, h𝓜.1, h𝓜.2.1, h𝓜.2.2.1, h𝓜.2.2.2.1, Classical.choice h𝓜.2.2.2.2⟩

@[simp] theorem IsIntegralModel.toDVRModel_total {𝓜 : Over (Spec (.of R))}
    (h𝓜 : IsIntegralModel R K toK 𝓜) : h𝓜.toDVRModel.total = 𝓜.left := by rfl

end DVRBridge

section TowerAndReduction

/-- Base change of an `R`-scheme `𝓜 : Over (Spec R)` along an `R`-algebra `S` (`R → S`). -/
@[expose] def scalarBaseChangeOver (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (𝓜 : Over (Spec (.of R))) : Over (Spec (.of S)) := TauCeti.genericFiber R S 𝓜.hom

@[simp] theorem scalarBaseChangeOver_left (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (𝓜 : Over (Spec (.of R))) :
    (scalarBaseChangeOver R S 𝓜).left = (TauCeti.genericFiber R S 𝓜.hom).left := rfl

theorem scalarBaseChangeOver_hom (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (𝓜 : Over (Spec (.of R))) :
    (scalarBaseChangeOver R S 𝓜).hom = (TauCeti.genericFiber R S 𝓜.hom).hom := by rfl

section ScalarBaseChange

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] {X : Scheme.{u}}
variable {toK : X ⟶ Spec (.of K)} {𝓜 : Over (Spec (.of R))}

/-- `IsIntegralModel` is stable under scalar-tower base change `R → S → K`. -/
theorem IsIntegralModel.scalarBaseChange (h𝓜 : IsIntegralModel R K toK 𝓜) (S : Type u)
    [CommRing S] [Algebra R S] [Algebra S K] [IsScalarTower R S K] :
    IsIntegralModel S K toK (scalarBaseChangeOver R S 𝓜) := by
  obtain ⟨hF, hLFP, hQC, hQS, ⟨e⟩⟩ := h𝓜
  refine ⟨?_, ?_, ?_, ?_,
    ⟨((TauCeti.genericFiberTowerNatIso R S K).symm.app (Over.mk 𝓜.hom)) ≪≫ e⟩⟩
  all_goals dsimp only [scalarBaseChangeOver]; rw [TauCeti.genericFiber_hom]; infer_instance

/-- `IsProperIntegralModel` is stable under scalar-tower base change `R → S → K`. -/
theorem IsProperIntegralModel.scalarBaseChange (h𝓜 : IsProperIntegralModel R K toK 𝓜)
    (S : Type u) [CommRing S] [Algebra R S] [Algebra S K] [IsScalarTower R S K] :
    IsProperIntegralModel S K toK (scalarBaseChangeOver R S 𝓜) :=
  ⟨h𝓜.1.scalarBaseChange S, by
    have := h𝓜.2; dsimp only [scalarBaseChangeOver]; rw [TauCeti.genericFiber_hom]; infer_instance⟩

/-- `IsSmoothIntegralModel` is stable under scalar-tower base change `R → S → K`. -/
theorem IsSmoothIntegralModel.scalarBaseChange (h𝓜 : IsSmoothIntegralModel R K toK 𝓜)
    (S : Type u) [CommRing S] [Algebra R S] [Algebra S K] [IsScalarTower R S K] :
    IsSmoothIntegralModel S K toK (scalarBaseChangeOver R S 𝓜) :=
  ⟨h𝓜.1.scalarBaseChange S, by
    have := h𝓜.2; dsimp only [scalarBaseChangeOver]; rw [TauCeti.genericFiber_hom]; infer_instance⟩

end ScalarBaseChange

/-- Localization of an `R`-scheme `𝓜 : Over (Spec R)` at a height-one prime `v`, producing a scheme
over `Spec (Localization.AtPrime v.asIdeal)`. -/
@[expose]
def localizeOverAtPrime {R : Type u} [CommRing R]
    (𝓜 : Over (Spec (.of R))) (v : IsDedekindDomain.HeightOneSpectrum R) :
    Over (Spec (.of (Localization.AtPrime v.asIdeal))) :=
  scalarBaseChangeOver R (Localization.AtPrime v.asIdeal) 𝓜

/-- Localizing an integral model over an integral domain `R` at a height-one prime `v` yields a
local integral model over `Localization.AtPrime v.asIdeal`. -/
theorem IsIntegralModel.localizeAtPrime {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}} {toK : X ⟶ Spec (.of K)}
    {𝓜 : Over (Spec (.of R))} (h𝓜 : IsIntegralModel R K toK 𝓜)
    (v : IsDedekindDomain.HeightOneSpectrum R) :
    IsIntegralModel (Localization.AtPrime v.asIdeal) K toK (localizeOverAtPrime 𝓜 v) :=
  h𝓜.scalarBaseChange (Localization.AtPrime v.asIdeal)

/-- The **reduction (special fiber) modulo a prime ideal `𝔭 ∈ Spec R`** of an `R`-scheme `𝓜`,
viewed as a scheme over `Spec κ(𝔭)` where `κ(𝔭) = 𝔭.asIdeal.ResidueField`. -/
@[expose]
def primeFiberOver {R : Type u} [CommRing R] (𝓜 : Over (Spec (.of R))) (𝔭 : PrimeSpectrum R) :
    Over (Spec (.of 𝔭.asIdeal.ResidueField)) :=
  TauCeti.genericFiber R 𝔭.asIdeal.ResidueField 𝓜.hom

/-- Unfolding formula for `primeFiberOver`. -/
theorem primeFiberOver_def {R : Type u} [CommRing R] (𝓜 : Over (Spec (.of R)))
    (𝔭 : PrimeSpectrum R) :
    primeFiberOver 𝓜 𝔭 = TauCeti.genericFiber R 𝔭.asIdeal.ResidueField 𝓜.hom := by rfl

/-- Smoothness of `𝓜 ⟶ Spec R` implies smoothness of its reduction modulo every prime ideal
`𝔭 ∈ Spec R`. -/
theorem smooth_primeFiberOver {R : Type u} [CommRing R] {𝓜 : Over (Spec (.of R))}
    (h𝓜 : Smooth 𝓜.hom) (𝔭 : PrimeSpectrum R) : Smooth (primeFiberOver 𝓜 𝔭).hom := by
  rw [primeFiberOver_def, TauCeti.genericFiber_hom]; infer_instance

/-- Restriction of an integral `R`-section `s : 𝟙_ (Over (Spec R)) ⟶ 𝓜` to its induced `K`-rational
point `Spec K ⟶ X` on the generic fiber along a generic-fiber identification `e`. -/
def sectionToGenericPoint {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{u}} {toK : X ⟶ Spec (.of K)} (𝓜 : Over (Spec (.of R)))
    (e : TauCeti.genericFiber R K 𝓜.hom ≅ Over.mk toK)
    (s : 𝟙_ (Over (Spec (.of R))) ⟶ 𝓜) : Spec (.of K) ⟶ X :=
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  (Functor.LaxMonoidal.ε F ≫
    F.map (s ≫ (Over.homMk (𝟙 𝓜.left) (Category.id_comp 𝓜.hom) : 𝓜 ⟶ Over.mk 𝓜.hom)) ≫ e.hom).left

/-- Unfolding formula for `sectionToGenericPoint`. -/
theorem sectionToGenericPoint_def {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{u}} {toK : X ⟶ Spec (.of K)} (𝓜 : Over (Spec (.of R)))
    (e : TauCeti.genericFiber R K 𝓜.hom ≅ Over.mk toK) (s : 𝟙_ (Over (Spec (.of R))) ⟶ 𝓜) :
    let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    sectionToGenericPoint 𝓜 e s = (Functor.LaxMonoidal.ε F ≫
      F.map (s ≫ (Over.homMk (𝟙 𝓜.left) (Category.id_comp 𝓜.hom) : 𝓜 ⟶ Over.mk 𝓜.hom)) ≫
      e.hom).left := by rfl

/-- `sectionToGenericPoint 𝓜 e s` is a section of `toK : X ⟶ Spec K`. -/
@[simp] theorem sectionToGenericPoint_comp_toK {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{u}} {toK : X ⟶ Spec (.of K)} (𝓜 : Over (Spec (.of R)))
    (e : TauCeti.genericFiber R K 𝓜.hom ≅ Over.mk toK) (s : 𝟙_ (Over (Spec (.of R))) ⟶ 𝓜) :
    sectionToGenericPoint 𝓜 e s ≫ toK = 𝟙 (Spec (.of K)) := by
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let toMk : 𝓜 ⟶ Over.mk 𝓜.hom := Over.homMk (𝟙 𝓜.left) (Category.id_comp 𝓜.hom)
  exact (Functor.LaxMonoidal.ε F ≫ F.map (s ≫ toMk) ≫ e.hom).w

/-- Specialization (reduction modulo `𝔭`) of an integral `R`-section `s : 𝟙_ (Over (Spec R)) ⟶ 𝓜`
to a `κ(𝔭)`-rational point of the fiber `primeFiberOver 𝓜 𝔭`. -/
def reduceSectionAtPrime {R : Type u} [CommRing R] (𝓜 : Over (Spec (.of R))) (𝔭 : PrimeSpectrum R)
    (s : 𝟙_ (Over (Spec (.of R))) ⟶ 𝓜) :
    Spec (.of 𝔭.asIdeal.ResidueField) ⟶ (primeFiberOver 𝓜 𝔭).left :=
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R 𝔭.asIdeal.ResidueField)))
  (Functor.LaxMonoidal.ε F ≫
    F.map (s ≫ (Over.homMk (𝟙 𝓜.left) (Category.id_comp 𝓜.hom) : 𝓜 ⟶ Over.mk 𝓜.hom))).left

/-- Unfolding formula for `reduceSectionAtPrime`. -/
theorem reduceSectionAtPrime_def {R : Type u} [CommRing R] (𝓜 : Over (Spec (.of R)))
    (𝔭 : PrimeSpectrum R) (s : 𝟙_ (Over (Spec (.of R))) ⟶ 𝓜) :
    let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R 𝔭.asIdeal.ResidueField)))
    reduceSectionAtPrime 𝓜 𝔭 s = (Functor.LaxMonoidal.ε F ≫
      F.map (s ≫ (Over.homMk (𝟙 𝓜.left) (Category.id_comp 𝓜.hom) : 𝓜 ⟶ Over.mk 𝓜.hom))).left := by
  rfl

/-- `reduceSectionAtPrime 𝓜 𝔭 s` is a section over `Spec κ(𝔭)`. -/
@[simp] theorem reduceSectionAtPrime_comp_hom {R : Type u} [CommRing R] (𝓜 : Over (Spec (.of R)))
    (𝔭 : PrimeSpectrum R) (s : 𝟙_ (Over (Spec (.of R))) ⟶ 𝓜) :
    reduceSectionAtPrime 𝓜 𝔭 s ≫ (primeFiberOver 𝓜 𝔭).hom =
      𝟙 (Spec (.of 𝔭.asIdeal.ResidueField)) := by
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R 𝔭.asIdeal.ResidueField)))
  let toMk : 𝓜 ⟶ Over.mk 𝓜.hom := Over.homMk (𝟙 𝓜.left) (Category.id_comp 𝓜.hom)
  exact (Functor.LaxMonoidal.ε F ≫ F.map (s ≫ toMk)).w

/-- The tautological `R`-scheme `Spec R ⟶ Spec R` in `Over (Spec R)`. -/
@[expose] def specBaseOver (R : Type u) [CommRing R] : Over (Spec (.of R)) :=
  𝟙_ (Over (Spec (.of R)))

/-- Over any regular ring `R`, `specBaseOver R` is a proper, smooth, separated, regular integral
model of `Spec K ⟶ Spec K`. -/
theorem specBaseOver_properties (R K : Type u) [CommRing R] [IsRegularRing R] [Field K]
    [Algebra R K] : IsProperIntegralModel R K (𝟙 (Spec (.of K))) (specBaseOver R) ∧
      IsSmoothIntegralModel R K (𝟙 (Spec (.of K))) (specBaseOver R) ∧
      IsSeparatedIntegralModel R K (𝟙 (Spec (.of K))) (specBaseOver R) ∧
      IsRegularIntegralModel R K (𝟙 (Spec (.of K))) (specBaseOver R) := by
  have hProper : IsProper (𝟙 (Spec (.of R))) := @IsProper.instOfIsFinite _ _ (𝟙 _)
    (@IsFinite.instOfIsClosedImmersion _ _ (𝟙 _) (@IsClosedImmersion.instOfIsIsoScheme _ _ (𝟙 _)
      inferInstance))
  have hSmooth : Smooth (𝟙 (Spec (.of R))) :=
    @instSmoothOfIsOpenImmersion _ _ (𝟙 _) (@IsOpenImmersion.of_isIso _ _ (𝟙 _) inferInstance)
  have hInt : IsIntegralModel R K (𝟙 (Spec (.of K))) (specBaseOver R) :=
    ⟨inferInstanceAs (Flat (𝟙 (Spec (.of R)))),
      inferInstanceAs (LocallyOfFinitePresentation (𝟙 (Spec (.of R)))),
      inferInstanceAs (QuasiCompact (𝟙 (Spec (.of R)))),
      inferInstanceAs (QuasiSeparated (𝟙 (Spec (.of R)))),
      ⟨(Functor.Monoidal.εIso
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))))).symm⟩⟩
  exact ⟨⟨hInt, hProper⟩, ⟨hInt, hSmooth⟩, ⟨hInt, hProper.toIsSeparated⟩,
    ⟨hInt, TauCeti.AlgebraicGeometry.isRegular_Spec (.of R)⟩⟩

/-- The projective line `ℙ¹_R ⟶ Spec R` viewed as an object of `Over (Spec R)`. -/
@[expose] def projectiveLineOver (R : Type u) [CommRing R] : Over (Spec (.of R)) :=
  Over.mk (TauCeti.AlgebraicGeometry.projectiveLine R ↘ Spec (.of R))

/-- Over any nontrivial commutative ring `R`, `projectiveLineOver R` is nonempty and forms a proper,
smooth integral model of `ℙ¹_K ⟶ Spec K`. -/
theorem projectiveLineOver_isProper_and_isSmooth (R K : Type u) [CommRing R] [Nontrivial R]
    [Field K] [Algebra R K] : Nonempty (projectiveLineOver R).left ∧
      IsProperIntegralModel R K (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
        (projectiveLineOver R) ∧
      IsSmoothIntegralModel R K (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
        (projectiveLineOver R) := by
  let pb := TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection R K
  let p1R := TauCeti.AlgebraicGeometry.projectiveLine R ↘ Spec (.of R)
  have hInt : IsIntegralModel R K (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
      (projectiveLineOver R) :=
    ⟨inferInstanceAs (Flat p1R), inferInstanceAs (LocallyOfFinitePresentation p1R),
      inferInstanceAs (QuasiCompact p1R), inferInstanceAs (QuasiSeparated p1R),
      ⟨Over.isoMk pb.isoPullback.symm (by
        rw [TauCeti.genericFiber_hom]; exact pb.isoPullback_inv_snd)⟩⟩
  have hne : Nonempty (TauCeti.AlgebraicGeometry.projectiveLine R) :=
    let _ := (TauCeti.AlgebraicGeometry.projectiveLine.awayEquivPolynomial R 0).toEquiv.nontrivial
    Nonempty.map (TauCeti.AlgebraicGeometry.projectiveLine.awayι R 0) inferInstance
  exact ⟨hne, ⟨hInt, inferInstanceAs (IsProper p1R)⟩,
    ⟨hInt, SmoothOfRelativeDimension.smooth 1 p1R⟩⟩

/-- An `R`-scheme `𝓜` has **good integral reduction at a prime ideal `𝔭 ∈ Spec R`** as a model of
`toK : X ⟶ Spec K` if `𝓜` is a proper integral model whose reduction `primeFiberOver 𝓜 𝔭` is
smooth over `Spec κ(𝔭)`. -/
@[expose]
def HasGoodIntegralReductionAt (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{u}} (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R)))
    (𝔭 : PrimeSpectrum R) : Prop :=
  IsProperIntegralModel R K toK 𝓜 ∧ Smooth (primeFiberOver 𝓜 𝔭).hom

/-- Definitional unfolding of `HasGoodIntegralReductionAt`. -/
theorem hasGoodIntegralReductionAt_def (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{u}} (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R))) (𝔭 : PrimeSpectrum R) :
    HasGoodIntegralReductionAt R K toK 𝓜 𝔭 =
      (IsProperIntegralModel R K toK 𝓜 ∧ Smooth (primeFiberOver 𝓜 𝔭).hom) := rfl

/-- Logical characterization of `HasGoodIntegralReductionAt`. -/
@[grind =] theorem hasGoodIntegralReductionAt_iff (R K : Type u) [CommRing R] [Field K]
    [Algebra R K] {X : Scheme.{u}} (toK : X ⟶ Spec (.of K)) (𝓜 : Over (Spec (.of R)))
    (𝔭 : PrimeSpectrum R) : HasGoodIntegralReductionAt R K toK 𝓜 𝔭 ↔
      IsProperIntegralModel R K toK 𝓜 ∧ Smooth (primeFiberOver 𝓜 𝔭).hom := Iff.rfl

/-- Every proper smooth integral model over `Spec R` has good reduction at every prime `𝔭`. -/
theorem HasGoodIntegralReductionAt.of_proper_of_smooth {R K : Type u} [CommRing R] [Field K]
    [Algebra R K] {X : Scheme.{u}} {toK : X ⟶ Spec (.of K)} {𝓜 : Over (Spec (.of R))}
    (hp : IsProperIntegralModel R K toK 𝓜) (hs : IsSmoothIntegralModel R K toK 𝓜)
    (𝔭 : PrimeSpectrum R) : HasGoodIntegralReductionAt R K toK 𝓜 𝔭 :=
  ⟨hp, smooth_primeFiberOver hs.2 𝔭⟩

end TowerAndReduction

/-! ### 2. Semistable curve reduction and semi-abelian group schemes -/

section SemistableCurve

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
variable [Algebra R K] [IsFractionRing R K]

/-- A curve `toK : C ⟶ Spec K` over the fraction field of a discrete valuation ring `R` has
**semistable (nodal) reduction over `R`** if it admits a proper flat finitely presented model over
`Spec R` with at worst nodal curves as fibers (`TauCeti.HasNodalReduction R K C toK`). -/
@[expose] def HasSemistableCurveReduction (C : Scheme.{u}) (toK : C ⟶ Spec (.of K)) : Prop :=
  TauCeti.HasNodalReduction R K C toK

/-- Unfolding formula for `HasSemistableCurveReduction`. -/
theorem hasSemistableCurveReduction_def (C : Scheme.{u}) (toK : C ⟶ Spec (.of K)) :
    HasSemistableCurveReduction R K C toK = TauCeti.HasNodalReduction R K C toK := rfl

end SemistableCurve

/-- Good curve reduction over a discrete valuation ring implies semistable curve reduction. -/
theorem HasSemistableCurveReduction.of_hasGoodReduction {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
    (h : PaperLib.AlgebraicGeometry.HasGoodReduction R K C toK) :
    HasSemistableCurveReduction R K C toK := h.hasNodalReduction

/-- The `r`-dimensional split algebraic torus `(𝔾_{m, k})^r` in `Grp (Over (Spec k))`, defined by
iterated monoidal product of `TauCeti.DiagonalizableGroup.multiplicativeGroupScheme k`. -/
@[expose] def torusPower (k : Type u) [CommRing k] : ℕ → Grp (Over (Spec (.of k)))
  | 0 => Grp.trivial (Over (Spec (.of k)))
  | r + 1 => torusPower k r ⊗ TauCeti.DiagonalizableGroup.multiplicativeGroupScheme k

@[simp] theorem torusPower_zero (k : Type u) [CommRing k] :
    torusPower k 0 = Grp.trivial (Over (Spec (.of k))) := by rfl

@[simp] theorem torusPower_succ (k : Type u) [CommRing k] (r : ℕ) :
    torusPower k (r + 1) =
      torusPower k r ⊗ TauCeti.DiagonalizableGroup.multiplicativeGroupScheme k := by rfl

/-- Geometric base change `G ×_{Spec k} Spec (AlgebraicClosure k)` of a group scheme `G` over a
field `k`. -/
@[expose] def baseChangeAlgClosureGrp (k : Type u) [Field k] (G : Grp (Over (Spec (.of k)))) :
    Grp (Over (Spec (.of (AlgebraicClosure k)))) :=
  let _ : (Over.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).Monoidal :=
    Over.instBraidedPullback.toMonoidal
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).mapGrp.obj G

/-- A commutative group scheme `G` over a field `k` is **semi-abelian** (SGA 7 I, Exposé IX;
Bosch–Lütkebohmert–Raynaud 1990, §7.4) if it is smooth and geometrically connected over `Spec k`,
commutative, and its geometric base change `baseChangeAlgClosureGrp k G` fits into an exact
sequence `1 → (𝔾_m)^r →[j] G_{k̄} →[π] B → 1` where `B` is an abelian variety over
`AlgebraicClosure k`, `j` is a closed subgroup immersion, `π` is surjective, and `j = ker(π)`. -/
@[expose] def IsSemiAbelianScheme (k : Type u) [Field k] (G : Grp (Over (Spec (.of k)))) : Prop :=
  Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧ IsCommMonObj G.X ∧
    ∃ (r : ℕ) (B : TauCeti.AlgebraicGeometry.AbelianVariety (AlgebraicClosure k))
      (j : torusPower (AlgebraicClosure k) r ⟶ baseChangeAlgClosureGrp k G)
      (π : baseChangeAlgClosureGrp k G ⟶ Grp.mk B.toOver) (hcomm : j ≫ π = 0),
      IsClosedImmersion j.hom.hom.left ∧ Function.Surjective π.hom.hom.left ∧
        Nonempty (IsLimit (KernelFork.ofι j hcomm))

/-- Logical characterization of `IsSemiAbelianScheme`. -/
theorem isSemiAbelianScheme_iff {k : Type u} [Field k] (G : Grp (Over (Spec (.of k)))) :
    IsSemiAbelianScheme k G ↔ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧ IsCommMonObj G.X ∧
      ∃ (r : ℕ) (B : TauCeti.AlgebraicGeometry.AbelianVariety (AlgebraicClosure k))
        (j : torusPower (AlgebraicClosure k) r ⟶ baseChangeAlgClosureGrp k G)
        (π : baseChangeAlgClosureGrp k G ⟶ Grp.mk B.toOver) (hcomm : j ≫ π = 0),
        IsClosedImmersion j.hom.hom.left ∧ Function.Surjective π.hom.hom.left ∧
          Nonempty (IsLimit (KernelFork.ofι j hcomm)) := Iff.rfl

/-- Every abelian variety `A` over a field `k` defines a semi-abelian group scheme over `k` with
toric rank `r = 0`. -/
theorem isSemiAbelianScheme_of_abelianVariety {k : Type u} [Field k]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety k) : IsSemiAbelianScheme k (Grp.mk A.toOver) := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  let GΩ := baseChangeAlgClosureGrp k (Grp.mk A.toOver); let B := A.baseChange (AlgebraicClosure k)
  have hB : Grp.mk B.toOver = GΩ := congrArg (fun C ↦ Grp.mk C.X)
    (TauCeti.AlgebraicGeometry.AbelianVariety.commGrpMk_baseChange_toOver A (AlgebraicClosure k))
  let eB : Grp.mk B.toOver ≅ GΩ := eqToIso hB; let π : GΩ ⟶ Grp.mk B.toOver := eB.inv
  let jB : Grp.trivial (Over (Spec (.of (AlgebraicClosure k)))) ⟶ Grp.mk B.toOver := 0
  let j : torusPower (AlgebraicClosure k) 0 ⟶ GΩ := jB ≫ eB.hom
  have hjB_closed : IsClosedImmersion jB.hom.hom.left := by
    have hleft : jB.hom.hom.left = η[B.toOver].left := rfl
    rw [hleft]; exact Scheme.Hom.isClosedImmersion_of_comp_eq_id η[B.toOver].left η[B.toOver].w
  have : IsIso eB.hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Grp.forget _ ⋙ Over.forget _).map eB.hom))
  have hj_closed : IsClosedImmersion j.hom.hom.left :=
    @IsClosedImmersion.comp _ _ _ jB.hom.hom.left eB.hom.hom.hom.left hjB_closed inferInstance
  have : IsIso π.hom.hom.left := inferInstanceAs (IsIso ((Grp.forget _ ⋙ Over.forget _).map π))
  have hπ_surj : Function.Surjective π.hom.hom.left :=
    (ConcreteCategory.bijective_of_isIso (Scheme.forgetToTop.map π.hom.hom.left)).surjective
  have hzeroT : IsZero (torusPower (AlgebraicClosure k) 0) :=
    Grp.isZero_trivial (Over (Spec (.of (AlgebraicClosure k))))
  have hcomm : j ≫ π = 0 := by rw [hzeroT.eq_of_src j 0, HasZeroMorphisms.zero_comp]
  have : IsIso π := inferInstance
  exact ⟨0, B, j, π, hcomm, hj_closed, hπ_surj,
    ⟨KernelFork.IsLimit.ofMonoOfIsZero (KernelFork.ofι j hcomm) inferInstance hzeroT⟩⟩

/-- Non-connected finite group schemes fail semi-abelianness: over `ℚ`, the finite group scheme
`μ_{2, ℚ}` is not semi-abelian because its underlying space is disconnected. -/
theorem not_isSemiAbelianScheme_rootsOfUnity_two_rat :
    ¬ IsSemiAbelianScheme ℚ (TauCeti.RootsOfUnityGroup.groupScheme ℚ 2) := by
  intro ⟨_, hGC, _⟩
  exact TauCeti.GroupScheme.not_connectedSpace_rootsOfUnity_two_rat
    ((TauCeti.GroupScheme.connectedSpace_iff_geometricallyConnected
      (TauCeti.RootsOfUnityGroup.groupScheme ℚ 2)).mpr hGC)

end AlgebraicGeometry

/-! ### 3. Hodge bundles, identity components, component groups, and Tamagawa numbers -/

namespace GroupScheme

open TauCeti.GroupScheme

section HodgeBundle

open PaperLib.AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- The **Hodge invertible sheaf** `ω_{𝒢 / R} = det(e^* Ω¹_{𝒢 / Spec R})` of a smooth group scheme
`𝒢` over `Spec R`, defined as the determinant of the finite locally free sheaf of invariant
relative Kähler differentials. -/
@[expose] def hodgeBundle (𝒢 : Grp (Over (Spec (.of R)))) [Smooth 𝒢.X.hom] :
    TauCeti.AlgebraicGeometry.InvertibleSheaf (Spec (.of R)) :=
  (finiteLocallyFreeInvariantDifferentials 𝒢.X).det

/-- Unfolding formula for `GroupScheme.hodgeBundle`. -/
theorem hodgeBundle_def (𝒢 : Grp (Over (Spec (.of R)))) [Smooth 𝒢.X.hom] :
    hodgeBundle 𝒢 = (finiteLocallyFreeInvariantDifferentials 𝒢.X).det := by rfl

end HodgeBundle

section SpecialFiberAndComponentGroup

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- The **special-fiber group scheme** `𝒢_k = 𝒢 ×_{Spec R} Spec k` of a group scheme `𝒢` over a
local ring `(R, 𝔪)` with residue field `k = IsLocalRing.ResidueField R`. -/
@[expose] def specialFiberGrp (𝒢 : Grp (Over (Spec (.of R)))) :
    Grp (Over (Spec (.of (IsLocalRing.ResidueField R)))) :=
  let _ : (Over.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))))).Monoidal :=
    Over.instBraidedPullback.toMonoidal
  (Over.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))))).mapGrp.obj 𝒢

instance instIsCommMonObjSpecialFiberGrp (𝒢 : Grp (Over (Spec (.of R)))) [IsCommMonObj 𝒢.X] :
    IsCommMonObj (specialFiberGrp 𝒢).X := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R)))
  let _ : (Over.pullback s).Braided := Over.instBraidedPullback
  exact ((Over.pullback s).mapCommGrp.obj (CommGrp.mk 𝒢.X)).comm

instance instSmoothSpecialFiberGrp (𝒢 : Grp (Over (Spec (.of R)))) [Smooth 𝒢.X.hom] :
    Smooth (specialFiberGrp 𝒢).X.hom := by
  change Smooth (Limits.pullback.snd 𝒢.X.hom
    (Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R)))))
  infer_instance

instance instLocallyConnectedSpaceSpecialFiberGrp (𝒢 : Grp (Over (Spec (.of R))))
    [Smooth 𝒢.X.hom] : LocallyConnectedSpace (specialFiberGrp 𝒢).X.left :=
  have : LocallyOfFiniteType (specialFiberGrp 𝒢).X.hom := by
    have : LocallyOfFinitePresentation 𝒢.X.hom := inferInstance
    have : LocallyOfFiniteType 𝒢.X.hom := inferInstance
    change LocallyOfFiniteType (Limits.pullback.snd 𝒢.X.hom _); infer_instance
  locallyConnectedSpace_of_locallyOfFiniteType (specialFiberGrp 𝒢)

/-- The **identity component** `𝒢_k⁰` of the special fiber of a smooth group scheme `𝒢` over a
local ring `R`, realized as a clopen geometrically connected normal subgroup scheme of `𝒢_k`. -/
@[expose] def specialFiberIdentityComponent (𝒢 : Grp (Over (Spec (.of R)))) [Smooth 𝒢.X.hom] :
    Grp (Over (Spec (.of (IsLocalRing.ResidueField R)))) := identityComponent (specialFiberGrp 𝒢)

/-- Canonical clopen subgroup-scheme inclusion `𝒢_k⁰ ⟶ 𝒢_k` on the special fiber. -/
@[expose] def specialFiberIdentityComponentι (𝒢 : Grp (Over (Spec (.of R)))) [Smooth 𝒢.X.hom] :
    specialFiberIdentityComponent 𝒢 ⟶ specialFiberGrp 𝒢 := identityComponentι (specialFiberGrp 𝒢)

/-- The **group of connected components** `Φ(𝒢, k') := 𝒢_k(k') / 𝒢_k⁰(k')` of the special fiber of
a smooth group scheme `𝒢` over a local ring `R`, valued in an arbitrary field extension `k'` of
`IsLocalRing.ResidueField R`. -/
@[expose] def componentGroup (𝒢 : Grp (Over (Spec (.of R)))) [Smooth 𝒢.X.hom]
    (k' : Type u) [Field k'] [Algebra (IsLocalRing.ResidueField R) k'] : Type u :=
  let Z : Over (Spec (.of (IsLocalRing.ResidueField R))) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (IsLocalRing.ResidueField R) k')))
  let hom0 : Additive (Z ⟶ (specialFiberIdentityComponent 𝒢).X) →+
      Additive (Z ⟶ (specialFiberGrp 𝒢).X) :=
    MonoidHom.toAdditive (IsMonHom.monoidHom (specialFiberIdentityComponentι 𝒢).hom.hom Z)
  Additive (Z ⟶ (specialFiberGrp 𝒢).X) ⧸ hom0.range

instance instAddCommGroupComponentGroup (𝒢 : Grp (Over (Spec (.of R)))) [Smooth 𝒢.X.hom]
    [IsCommMonObj 𝒢.X] (k' : Type u) [Field k'] [Algebra (IsLocalRing.ResidueField R) k'] :
    AddCommGroup (componentGroup 𝒢 k') := by dsimp [componentGroup]; infer_instance

/-- The **Tamagawa number** `c(𝒢) = #Φ(𝒢, k)` of a smooth group scheme `𝒢` over a local ring `R`,
defined as the cardinality of its residue-field-rational component group. -/
@[expose] def tamagawaNumber (𝒢 : Grp (Over (Spec (.of R)))) [Smooth 𝒢.X.hom] : ℕ :=
  Nat.card (componentGroup 𝒢 (IsLocalRing.ResidueField R))

/-- Unfolding formula for `GroupScheme.tamagawaNumber`. -/
theorem tamagawaNumber_def (𝒢 : Grp (Over (Spec (.of R)))) [Smooth 𝒢.X.hom] :
    tamagawaNumber 𝒢 = Nat.card (componentGroup 𝒢 (IsLocalRing.ResidueField R)) := by rfl

/-- When the special fiber `𝒢_k` is connected (as in good reduction), `𝒢_k⁰ ⟶ 𝒢_k` is an
isomorphism and `Φ(𝒢, k')` is trivial for every extension `k' / k`. -/
theorem subsingleton_componentGroup_of_connectedSpace (𝒢 : Grp (Over (Spec (.of R))))
    [Smooth 𝒢.X.hom] [ConnectedSpace (specialFiberGrp 𝒢).X.left]
    (k' : Type u) [Field k'] [Algebra (IsLocalRing.ResidueField R) k'] :
    Subsingleton (componentGroup 𝒢 k') := by
  have : IsIso (specialFiberIdentityComponentι 𝒢) :=
    (isIso_identityComponentι_iff_connectedSpace (specialFiberGrp 𝒢)).mpr inferInstance
  have : IsIso (specialFiberIdentityComponentι 𝒢).hom.hom :=
    inferInstanceAs (IsIso ((Grp.forget _).map (specialFiberIdentityComponentι 𝒢)))
  let Z : Over (Spec (.of (IsLocalRing.ResidueField R))) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (IsLocalRing.ResidueField R) k')))
  let hom0 : Additive (Z ⟶ (specialFiberIdentityComponent 𝒢).X) →+
      Additive (Z ⟶ (specialFiberGrp 𝒢).X) :=
    MonoidHom.toAdditive (IsMonHom.monoidHom (specialFiberIdentityComponentι 𝒢).hom.hom Z)
  have htop : hom0.range = ⊤ := (AddSubgroup.eq_top_iff' _).mpr fun y ↦
    ⟨Additive.ofMul (Additive.toMul y ≫ inv (specialFiberIdentityComponentι 𝒢).hom.hom), by
      change Additive.ofMul ((Additive.toMul y ≫ inv (specialFiberIdentityComponentι 𝒢).hom.hom) ≫
        (specialFiberIdentityComponentι 𝒢).hom.hom) = y; simp⟩
  change Subsingleton (Additive (Z ⟶ (specialFiberGrp 𝒢).X) ⧸ hom0.range)
  rw [htop]; exact QuotientAddGroup.subsingleton_quotient_top

/-- When the special fiber `𝒢_k` is connected, its Tamagawa number `c(𝒢)` equals `1`. -/
theorem tamagawaNumber_eq_one_of_connectedSpace (𝒢 : Grp (Over (Spec (.of R))))
    [Smooth 𝒢.X.hom] [ConnectedSpace (specialFiberGrp 𝒢).X.left] : tamagawaNumber 𝒢 = 1 := by
  have := subsingleton_componentGroup_of_connectedSpace 𝒢 (IsLocalRing.ResidueField R)
  let _ : Unique (componentGroup 𝒢 (IsLocalRing.ResidueField R)) :=
    uniqueOfSubsingleton (by dsimp [componentGroup]; exact QuotientAddGroup.mk 0)
  rw [tamagawaNumber_def, Nat.card_unique]

end SpecialFiberAndComponentGroup

end GroupScheme

/-! ### 4. Néron models of abelian varieties, functoriality, and properness sharpness -/

namespace AlgebraicGeometry.AbelianVariety

open TauCeti.AlgebraicGeometry (AbelianVariety)
open TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry.AbelianVariety

section GoodAtPrime

variable {R K : Type u} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
variable [IsFractionRing R K]

/-- Good reduction of an abelian variety `A` over the fraction field `K` of a Dedekind domain `R`
at a height-one prime ideal `v` of `R` (defined via the DVR localization `R_v`). -/
@[expose]
def HasGoodReductionAtPrime (v : IsDedekindDomain.HeightOneSpectrum R) (A : AbelianVariety K) :
    Prop :=
  HasGoodReduction (Localization.AtPrime v.asIdeal) K A

/-- Unfolding formula for `HasGoodReductionAtPrime`. -/
theorem hasGoodReductionAtPrime_def (v : IsDedekindDomain.HeightOneSpectrum R)
    (A : AbelianVariety K) :
    HasGoodReductionAtPrime v A = HasGoodReduction (Localization.AtPrime v.asIdeal) K A := rfl

/-- Logical characterization of `HasGoodReductionAtPrime`. -/
@[simp, grind =] theorem hasGoodReductionAtPrime_iff (v : IsDedekindDomain.HeightOneSpectrum R)
    (A : AbelianVariety K) :
    HasGoodReductionAtPrime v A ↔ HasGoodReduction (Localization.AtPrime v.asIdeal) K A := Iff.rfl

/-- Good reduction at a prime `v` is preserved under `K`-isomorphism of abelian varieties. -/
theorem HasGoodReductionAtPrime.of_iso {v : IsDedekindDomain.HeightOneSpectrum R}
    {A B : AbelianVariety K} (h : HasGoodReductionAtPrime v A) (e : A ≅ B) :
    HasGoodReductionAtPrime v B := HasGoodReduction.of_iso h e

end GoodAtPrime

/-- Underlying `Over (Spec K)` isomorphism `(Over.pullback (Spec (R → K))).obj 𝓝.X ≅ A.toOver` of a
generic-fiber group-scheme identification `e`. -/
@[expose] def grpGenericFiberIsoOver {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {A : TauCeti.AlgebraicGeometry.AbelianVariety K} {𝓝 : Grp (Over (Spec (.of R)))}
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj 𝓝 ≅
      Grp.mk A.toOver) :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj 𝓝.X ≅ A.toOver :=
  (Grp.forget _).mapIso e

/-- A group scheme `𝓝 : Grp (Over (Spec R))` equipped with a generic-fiber group-scheme isomorphism
`e : 𝓝 ×_{Spec R} Spec K ≅ A` satisfies the **Néron model axioms and Néron mapping property**
(Bosch–Lütkebohmert–Raynaud 1990, Definition 1.2/1) if `𝓝` is commutative, smooth, separated, and
quasi-compact over `Spec R`, and every `K`-morphism `uK : Y_K ⟶ A` from the generic fiber of a
smooth `R`-scheme `Y` extends uniquely to an `R`-morphism `u : Y ⟶ 𝓝`. -/
def HasNeronMappingProperty (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) (𝓝 : Grp (Over (Spec (.of R))))
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj 𝓝 ≅
      Grp.mk A.toOver) : Prop :=
  IsCommMonObj 𝓝.X ∧ Smooth 𝓝.X.hom ∧ IsSeparated 𝓝.X.hom ∧ QuasiCompact 𝓝.X.hom ∧
    ∀ (Y : Over (Spec (.of R))) [Smooth Y.hom]
      (uK : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj Y ⟶ A.toOver),
      ∃! u : Y ⟶ 𝓝.X, ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map u) ≫
        (grpGenericFiberIsoOver e).hom = uK

/-- Logical characterization of `HasNeronMappingProperty`. -/
@[grind =] theorem hasNeronMappingProperty_iff (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) (𝓝 : Grp (Over (Spec (.of R))))
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj 𝓝 ≅
      Grp.mk A.toOver) :
    HasNeronMappingProperty R K A 𝓝 e ↔
      IsCommMonObj 𝓝.X ∧ Smooth 𝓝.X.hom ∧ IsSeparated 𝓝.X.hom ∧ QuasiCompact 𝓝.X.hom ∧
        ∀ (Y : Over (Spec (.of R))) [Smooth Y.hom]
          (uK : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj Y ⟶
            A.toOver),
          ∃! u : Y ⟶ 𝓝.X,
            ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map u) ≫
              (grpGenericFiberIsoOver e).hom = uK := by rfl

/-- A group scheme `𝓝 : Grp (Over (Spec R))` is a **Néron model** of an abelian variety `A` over
`K` relative to `R → K` if it admits a generic-fiber group-scheme isomorphism `e : 𝓝_K ≅ A`
satisfying `HasNeronMappingProperty`. -/
@[expose] def IsNeronModel (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) (𝓝 : Grp (Over (Spec (.of R)))) : Prop :=
  ∃ e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj 𝓝 ≅
      Grp.mk A.toOver,
    HasNeronMappingProperty R K A 𝓝 e

/-- Logical characterization of `AbelianVariety.IsNeronModel`. -/
@[grind =] theorem isNeronModel_iff (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) (𝓝 : Grp (Over (Spec (.of R)))) :
    IsNeronModel R K A 𝓝 ↔ ∃ e, HasNeronMappingProperty R K A 𝓝 e := Iff.rfl

namespace HasNeronMappingProperty

section General

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
variable {A B C : TauCeti.AlgebraicGeometry.AbelianVariety K}
variable {𝓝 𝓝A 𝓝B 𝓝C : Grp (Over (Spec (.of R)))}

/-- Commutativity of a Néron model group scheme. -/
theorem isCommMonObj {e} (h : HasNeronMappingProperty R K A 𝓝 e) : IsCommMonObj 𝓝.X := h.1

/-- Smoothness of a Néron model over `Spec R`. -/
theorem smooth {e} (h : HasNeronMappingProperty R K A 𝓝 e) : Smooth 𝓝.X.hom := h.2.1

/-- Separatedness of a Néron model over `Spec R`. -/
theorem isSeparated {e} (h : HasNeronMappingProperty R K A 𝓝 e) : IsSeparated 𝓝.X.hom := h.2.2.1

/-- Quasi-compactness of a Néron model over `Spec R`. -/
theorem quasiCompact {e} (h : HasNeronMappingProperty R K A 𝓝 e) :
    QuasiCompact 𝓝.X.hom := h.2.2.2.1

/-- Every Néron model defines both a smooth integral model and a separated integral model of
`A.toOver.hom : A.toScheme ⟶ Spec K` over `Spec R`. -/
theorem isSmooth_and_isSeparated_integralModel {e} (h : HasNeronMappingProperty R K A 𝓝 e) :
    IsSmoothIntegralModel R K A.toOver.hom 𝓝.X ∧
      IsSeparatedIntegralModel R K A.toOver.hom 𝓝.X := by
  have := smooth h; have := isSeparated h; have hQC := quasiCompact h
  have hInt : IsIntegralModel R K A.toOver.hom 𝓝.X :=
    ⟨inferInstance, inferInstance, hQC, inferInstance, ⟨(Grp.forget _).mapIso e⟩⟩
  exact ⟨⟨hInt, smooth h⟩, ⟨hInt, isSeparated h⟩⟩

/-- Canonical Néron extension `Y ⟶ 𝓝.X` of a generic-fiber morphism `uK : Y_K ⟶ A` for any smooth
`R`-scheme `Y`. -/
def lift {e} (h : HasNeronMappingProperty R K A 𝓝 e) (Y : Over (Spec (.of R))) [Smooth Y.hom]
    (uK : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj Y ⟶ A.toOver) :
    Y ⟶ 𝓝.X := (h.2.2.2.2 Y uK).choose

/-- The Néron extension `lift h Y uK` restricts to `uK` on the generic fiber. -/
@[simp] theorem lift_genericFiber {e} (h : HasNeronMappingProperty R K A 𝓝 e)
    (Y : Over (Spec (.of R))) [Smooth Y.hom]
    (uK : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj Y ⟶ A.toOver) :
    ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map (lift h Y uK)) ≫
      (grpGenericFiberIsoOver e).hom = uK := (h.2.2.2.2 Y uK).choose_spec.1

/-- Uniqueness half of the Néron mapping property: two `R`-morphisms from a smooth `R`-scheme `Y`
to `𝓝` with the same generic fiber are equal. -/
theorem hom_ext {e} (h : HasNeronMappingProperty R K A 𝓝 e) {Y : Over (Spec (.of R))}
    [Smooth Y.hom] {u₁ u₂ : Y ⟶ 𝓝.X}
    (heq : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map u₁ =
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map u₂) : u₁ = u₂ := by
  let uK := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map u₂ ≫
    (grpGenericFiberIsoOver e).hom
  exact ((h.2.2.2.2 Y uK).unique (by dsimp [uK]; rw [heq]) (lift_genericFiber h Y uK)).trans
    ((h.2.2.2.2 Y uK).unique rfl (lift_genericFiber h Y uK)).symm

/-- Uniqueness characterization of `lift h Y uK`. -/
theorem eq_lift_iff {e} (h : HasNeronMappingProperty R K A 𝓝 e) {Y : Over (Spec (.of R))}
    [Smooth Y.hom]
    {uK : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj Y ⟶ A.toOver}
    {u : Y ⟶ 𝓝.X} :
    u = lift h Y uK ↔ ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map u) ≫
      (grpGenericFiberIsoOver e).hom = uK :=
  ⟨fun hu ↦ hu ▸ lift_genericFiber h Y uK,
   fun hu ↦ (h.2.2.2.2 Y uK).unique hu (lift_genericFiber h Y uK)⟩

private instance instSmoothTensorOver {S : Scheme.{u}} (Y₁ Y₂ : Over S)
    [Smooth Y₁.hom] [Smooth Y₂.hom] : Smooth (Y₁ ⊗ Y₂).hom := by
  change Smooth (Limits.pullback.fst Y₁.hom Y₂.hom ≫ Y₁.hom)
  exact MorphismProperty.comp_mem @Smooth _ _ inferInstance inferInstance

private instance instSmoothUnitOver (S : Scheme.{u}) : Smooth (𝟙_ (Over S)).hom := by
  change Smooth (𝟙 S)
  exact @instSmoothOfIsOpenImmersion _ _ (𝟙 S) (@IsOpenImmersion.of_isIso _ _ (𝟙 S) inferInstance)

private theorem isMonHom_lift {eA} {eB} (hA : HasNeronMappingProperty R K A 𝓝A eA)
    (hB : HasNeronMappingProperty R K B 𝓝B eB) (f : A ⟶ B) :
    have := smooth hA
    IsMonHom (lift hB 𝓝A.X ((grpGenericFiberIsoOver eA).hom ≫ Hom.toOverHom f)) := by
  have := smooth hA; let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let u := lift hB 𝓝A.X ((grpGenericFiberIsoOver eA).hom ≫ Hom.toOverHom f)
  have hu : F.map u ≫ (grpGenericFiberIsoOver eB).hom =
      (grpGenericFiberIsoOver eA).hom ≫ Hom.toOverHom f := lift_genericFiber hB _ _
  refine { one_hom := hom_ext hB ?_, mul_hom := hom_ext hB ?_ }
  · apply (cancel_mono (grpGenericFiberIsoOver eB).hom).mp
    apply (cancel_epi (Functor.LaxMonoidal.ε F)).mp
    calc Functor.LaxMonoidal.ε F ≫ F.map (η[𝓝A.X] ≫ u) ≫ (grpGenericFiberIsoOver eB).hom
        = (Functor.LaxMonoidal.ε F ≫ F.map η[𝓝A.X] ≫ (grpGenericFiberIsoOver eA).hom) ≫
            Hom.toOverHom f := by rw [F.map_comp, Category.assoc, hu]; simp only [Category.assoc]
      _ = η[B.toOver] := by
          have h1 : Functor.LaxMonoidal.ε F ≫ F.map η[𝓝A.X] ≫ (grpGenericFiberIsoOver eA).hom =
              η[A.toOver] := IsMonHom.one_hom (f := eA.hom.hom.hom)
          rw [h1, IsMonHom.one_hom (f := Hom.toOverHom f)]
      _ = Functor.LaxMonoidal.ε F ≫ F.map η[𝓝B.X] ≫ (grpGenericFiberIsoOver eB).hom :=
          (IsMonHom.one_hom (f := eB.hom.hom.hom)).symm
  · have hμA : Functor.LaxMonoidal.μ F 𝓝A.X 𝓝A.X ≫ (F.map μ[𝓝A.X] ≫
        (grpGenericFiberIsoOver eA).hom) =
        ((grpGenericFiberIsoOver eA).hom ⊗ₘ (grpGenericFiberIsoOver eA).hom) ≫ μ[A.toOver] :=
      (Category.assoc _ _ _).symm.trans (IsMonHom.mul_hom (f := eA.hom.hom.hom))
    have hμB : Functor.LaxMonoidal.μ F 𝓝B.X 𝓝B.X ≫ (F.map μ[𝓝B.X] ≫
        (grpGenericFiberIsoOver eB).hom) =
        ((grpGenericFiberIsoOver eB).hom ⊗ₘ (grpGenericFiberIsoOver eB).hom) ≫ μ[B.toOver] :=
      (Category.assoc _ _ _).symm.trans (IsMonHom.mul_hom (f := eB.hom.hom.hom))
    apply (cancel_mono (grpGenericFiberIsoOver eB).hom).mp
    apply (cancel_epi (Functor.LaxMonoidal.μ F 𝓝A.X 𝓝A.X)).mp
    calc Functor.LaxMonoidal.μ F 𝓝A.X 𝓝A.X ≫ F.map (μ[𝓝A.X] ≫ u) ≫
            (grpGenericFiberIsoOver eB).hom
        = (Functor.LaxMonoidal.μ F 𝓝A.X 𝓝A.X ≫ (F.map μ[𝓝A.X] ≫
            (grpGenericFiberIsoOver eA).hom)) ≫ Hom.toOverHom f := by
          rw [F.map_comp, Category.assoc, hu]; simp only [Category.assoc]
      _ = ((grpGenericFiberIsoOver eA).hom ⊗ₘ (grpGenericFiberIsoOver eA).hom) ≫
            (μ[A.toOver] ≫ Hom.toOverHom f) := by rw [hμA, Category.assoc]
      _ = (F.map u ⊗ₘ F.map u) ≫ (((grpGenericFiberIsoOver eB).hom ⊗ₘ
            (grpGenericFiberIsoOver eB).hom) ≫ μ[B.toOver]) := by
          rw [IsMonHom.mul_hom (f := Hom.toOverHom f), ← Category.assoc,
            tensorHom_comp_tensorHom, ← hu, ← tensorHom_comp_tensorHom, Category.assoc]
      _ = Functor.LaxMonoidal.μ F 𝓝A.X 𝓝A.X ≫ F.map ((u ⊗ₘ u) ≫ μ[𝓝B.X]) ≫
            (grpGenericFiberIsoOver eB).hom := by
          rw [← hμB, ← Category.assoc, Functor.LaxMonoidal.μ_natural, F.map_comp]
          simp only [Category.assoc]

/-- **Functoriality of Néron models** (Bosch–Lütkebohmert–Raynaud 1990, Proposition 1.2/2): every
homomorphism `f : A ⟶ B` over `K` extends uniquely to `𝓝A ⟶ 𝓝B` over `Spec R`. -/
def mapGrpHom {eA} {eB} (hA : HasNeronMappingProperty R K A 𝓝A eA)
    (hB : HasNeronMappingProperty R K B 𝓝B eB) (f : A ⟶ B) : 𝓝A ⟶ 𝓝B :=
  let _ := smooth hA; let _ := isMonHom_lift hA hB f
  Grp.homMk (lift hB 𝓝A.X ((grpGenericFiberIsoOver eA).hom ≫ Hom.toOverHom f))

/-- Underlying `R`-scheme morphism of `HasNeronMappingProperty.mapGrpHom`. -/
theorem mapGrpHom_hom {eA} {eB} (hA : HasNeronMappingProperty R K A 𝓝A eA)
    (hB : HasNeronMappingProperty R K B 𝓝B eB) (f : A ⟶ B) :
    have := smooth hA
    (mapGrpHom hA hB f).hom.hom =
      lift hB 𝓝A.X ((grpGenericFiberIsoOver eA).hom ≫ Hom.toOverHom f) := by rfl

/-- Compatibility of `mapGrpHom` with generic-fiber identifications. -/
@[simp] theorem mapGrpHom_genericFiber {eA} {eB} (hA : HasNeronMappingProperty R K A 𝓝A eA)
    (hB : HasNeronMappingProperty R K B 𝓝B eB) (f : A ⟶ B) :
    ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map
        (mapGrpHom hA hB f).hom.hom) ≫ (grpGenericFiberIsoOver eB).hom =
      (grpGenericFiberIsoOver eA).hom ≫ Hom.toOverHom f := by
  let _ := smooth hA; exact lift_genericFiber hB _ _

@[simp] theorem mapGrpHom_id {e} (h : HasNeronMappingProperty R K A 𝓝 e) :
    mapGrpHom h h (𝟙 A) = 𝟙 𝓝 := by
  have := smooth h; apply Grp.hom_ext; apply hom_ext h
  apply (cancel_mono (grpGenericFiberIsoOver e).hom).mp
  have hid : Hom.toOverHom (𝟙 A) = 𝟙 A.toOver := rfl
  rw [mapGrpHom_genericFiber, hid, Category.comp_id, Grp.id_hom_hom,
    CategoryTheory.Functor.map_id, Category.id_comp]

theorem mapGrpHom_comp {eA} {eB} {eC} (hA : HasNeronMappingProperty R K A 𝓝A eA)
    (hB : HasNeronMappingProperty R K B 𝓝B eB) (hC : HasNeronMappingProperty R K C 𝓝C eC)
    (f : A ⟶ B) (g : B ⟶ C) :
    mapGrpHom hA hC (f ≫ g) = mapGrpHom hA hB f ≫ mapGrpHom hB hC g := by
  have := smooth hA; apply Grp.hom_ext; apply hom_ext hC
  apply (cancel_mono (grpGenericFiberIsoOver eC).hom).mp
  rw [mapGrpHom_genericFiber hA hC (f ≫ g), Grp.comp_hom_hom, CategoryTheory.Functor.map_comp,
    Category.assoc, mapGrpHom_genericFiber hB hC g, ← Category.assoc,
    mapGrpHom_genericFiber hA hB f, Category.assoc]; rfl

/-- **Uniqueness of Néron models up to canonical group-scheme isomorphism**: any two Néron models
`(𝓝A, eA)` and `(𝓝B, eB)` of `A` over `Spec R` are canonically isomorphic in `Grp (Over (Spec R))`.
-/
def uniqueIso {e₁} {e₂} (h₁ : HasNeronMappingProperty R K A 𝓝A e₁)
    (h₂ : HasNeronMappingProperty R K A 𝓝B e₂) : 𝓝A ≅ 𝓝B where
  hom := mapGrpHom h₁ h₂ (𝟙 A); inv := mapGrpHom h₂ h₁ (𝟙 A)
  hom_inv_id := by rw [← mapGrpHom_comp, Category.id_comp, mapGrpHom_id]
  inv_hom_id := by rw [← mapGrpHom_comp, Category.id_comp, mapGrpHom_id]

@[simp] theorem uniqueIso_hom {e₁} {e₂} (h₁ : HasNeronMappingProperty R K A 𝓝A e₁)
    (h₂ : HasNeronMappingProperty R K A 𝓝B e₂) :
    (uniqueIso h₁ h₂).hom = mapGrpHom h₁ h₂ (𝟙 A) := by rfl

@[simp] theorem uniqueIso_inv {e₁} {e₂} (h₁ : HasNeronMappingProperty R K A 𝓝A e₁)
    (h₂ : HasNeronMappingProperty R K A 𝓝B e₂) :
    (uniqueIso h₁ h₂).inv = mapGrpHom h₂ h₁ (𝟙 A) := by rfl

/-- **Néron integral-point isomorphism** `𝓝(R) ≃+ A(K)`: applying the Néron mapping property to the
smooth identity `R`-scheme `Spec R` identifies integral sections of `𝓝` with `K`-rational points of
`A` as additive abelian groups. -/
def integralPointsAddEquiv {e} (h : HasNeronMappingProperty R K A 𝓝 e) :
    Additive (𝟙_ (Over (Spec (.of R))) ⟶ 𝓝.X) ≃+ RationalPoints A := by
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let eε := Functor.Monoidal.εIso F
  let toFun : (𝟙_ (Over (Spec (.of R))) ⟶ 𝓝.X) → (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :=
    fun s ↦ eε.hom ≫ (F.map s ≫ (grpGenericFiberIsoOver e).hom)
  let invFun : (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) → (𝟙_ (Over (Spec (.of R))) ⟶ 𝓝.X) :=
    fun x ↦ lift h (𝟙_ (Over (Spec (.of R)))) (eε.inv ≫ x)
  have hleft : Function.LeftInverse invFun toFun := fun s ↦ hom_ext h <|
    (cancel_mono (grpGenericFiberIsoOver e).hom).mp <|
      (lift_genericFiber h (𝟙_ (Over (Spec (.of R)))) _).trans (Iso.inv_hom_id_assoc eε _)
  have hright : Function.RightInverse invFun toFun := fun x ↦ by
    dsimp only [invFun, toFun]; rw [lift_genericFiber h, Iso.hom_inv_id_assoc]
  have hmul : ∀ s₁ s₂ : 𝟙_ (Over (Spec (.of R))) ⟶ 𝓝.X,
      toFun (s₁ * s₂) = toFun s₁ * toFun s₂ := fun s₁ s₂ ↦ by
    let G' : Grp (Over (Spec (.of K))) := F.mapGrp.obj 𝓝
    let φ' : G'.X ⟶ A.toOver := e.hom.hom.hom; let μIso := Functor.Monoidal.μIso F 𝓝.X 𝓝.X
    have h1 : (eε.hom ≫ F.map (s₁ * s₂) : 𝟙_ _ ⟶ G'.X) =
        (eε.hom ≫ F.map s₁ : 𝟙_ _ ⟶ G'.X) * (eε.hom ≫ F.map s₂ : 𝟙_ _ ⟶ G'.X) := by
      change Functor.LaxMonoidal.ε F ≫ F.map (CartesianMonoidalCategory.lift s₁ s₂ ≫ μ[𝓝.X]) =
        CartesianMonoidalCategory.lift (Functor.LaxMonoidal.ε F ≫ F.map s₁)
          (Functor.LaxMonoidal.ε F ≫ F.map s₂) ≫ (μIso.hom ≫ F.map μ[𝓝.X])
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc]
      congr 1; rw [← Iso.comp_inv_eq]; apply CartesianMonoidalCategory.hom_ext
      · have hmf : μIso.inv ≫ CartesianMonoidalCategory.fst (F.obj 𝓝.X) (F.obj 𝓝.X) =
            F.map (CartesianMonoidalCategory.fst 𝓝.X 𝓝.X) :=
          (Iso.inv_comp_eq _).mpr (Functor.Monoidal.μ_fst F 𝓝.X 𝓝.X).symm
        rw [Category.assoc, Category.assoc, hmf, ← F.map_comp, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst]
      · have hms : μIso.inv ≫ CartesianMonoidalCategory.snd (F.obj 𝓝.X) (F.obj 𝓝.X) =
            F.map (CartesianMonoidalCategory.snd 𝓝.X 𝓝.X) :=
          (Iso.inv_comp_eq _).mpr (Functor.Monoidal.μ_snd F 𝓝.X 𝓝.X).symm
        rw [Category.assoc, Category.assoc, hms, ← F.map_comp, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd]
    have hassoc (t : 𝟙_ (Over (Spec (.of R))) ⟶ 𝓝.X) :
        toFun t = (eε.hom ≫ F.map t : 𝟙_ _ ⟶ G'.X) ≫ φ' := (Category.assoc _ _ _).symm
    rw [hassoc (s₁ * s₂), hassoc s₁, hassoc s₂, h1]
    exact (IsMonHom.monoidHom φ' (𝟙_ (Over (Spec (.of K))))).map_mul _ _
  exact (MulEquiv.toAdditive ⟨⟨toFun, invFun, hleft, hright⟩, hmul⟩).trans
    { toFun := fun x ↦ PointGroup.ofPoint (Additive.toMul x)
      invFun := fun y ↦ Additive.ofMul (PointGroup.toPoint y)
      left_inv := fun x ↦ by simp [PointGroup.toPoint_ofPoint]
      right_inv := fun y ↦ by simp [PointGroup.ofPoint_toPoint]
      map_add' := fun x y ↦ PointGroup.ext (by simp) }

@[simp] theorem integralPointsAddEquiv_toPoint {e} (h : HasNeronMappingProperty R K A 𝓝 e)
    (s : Additive (𝟙_ (Over (Spec (.of R))) ⟶ 𝓝.X)) :
    PointGroup.toPoint (integralPointsAddEquiv h s) =
      (Functor.Monoidal.εIso
          (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K))))).hom ≫
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map
          (Additive.toMul s) ≫ (grpGenericFiberIsoOver e).hom) := by
  dsimp only [integralPointsAddEquiv]; simp [PointGroup.toPoint_ofPoint]

end General

/-- The trivial group scheme `Spec R` is the Néron model of the `0`-dimensional abelian variety
`TauCeti.AlgebraicGeometry.AbelianVariety.trivial K` over any commutative ring `R`. -/
theorem trivial (R K : Type u) [CommRing R] [Field K] [Algebra R K] :
    IsNeronModel R K (TauCeti.AlgebraicGeometry.AbelianVariety.trivial K)
      (Grp.trivial (Over (Spec (.of R)))) := by
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let 𝒢 := Grp.trivial (Over (Spec (.of R)))
  let eOver : F.obj 𝒢.X ≅ (TauCeti.AlgebraicGeometry.AbelianVariety.trivial K).toOver :=
    (isTerminalTensorUnit.isTerminalObj F).uniqueUpToIso (isTerminalTrivialToOver K)
  let e : F.mapGrp.obj 𝒢 ≅ Grp.mk (TauCeti.AlgebraicGeometry.AbelianVariety.trivial K).toOver :=
    Grp.mkIso eOver ((isTerminalTrivialToOver K).hom_ext _ _)
      ((isTerminalTrivialToOver K).hom_ext _ _)
  have hProper : IsProper (𝟙 (Spec (.of R))) :=
    @IsProper.instOfIsFinite _ _ (𝟙 _) (@IsFinite.instOfIsClosedImmersion _ _ (𝟙 _)
      (@IsClosedImmersion.instOfIsIsoScheme _ _ (𝟙 _) inferInstance))
  refine ⟨e, { mul_comm := Over.mkIdTerminal.hom_ext _ _ }, instSmoothUnitOver (Spec (.of R)),
    hProper.toIsSeparated, inferInstanceAs (QuasiCompact (𝟙 (Spec (.of R)))), fun Y _ _ ↦ ?_⟩
  exact ⟨toUnit Y, (isTerminalTrivialToOver K).hom_ext _ _,
    fun u _ ↦ Over.mkIdTerminal.hom_ext u (toUnit Y)⟩

/-- **Néron model of a product**: if `𝓝A` and `𝓝B` are Néron models of `A` and `B` over `Spec R`,
then `Grp.mk (𝓝A.X ⊗ 𝓝B.X)` is a Néron model of `A.prod B` over `Spec R`. -/
theorem prod {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {A B : TauCeti.AlgebraicGeometry.AbelianVariety K} {𝓝A 𝓝B : Grp (Over (Spec (.of R)))}
    {eA eB} (hA : HasNeronMappingProperty R K A 𝓝A eA)
    (hB : HasNeronMappingProperty R K B 𝓝B eB) :
    IsNeronModel R K (A.prod B) (Grp.mk (𝓝A.X ⊗ 𝓝B.X)) := by
  have := isCommMonObj hA; have := isCommMonObj hB; have := smooth hA; have := smooth hB
  have := isSeparated hA; have := isSeparated hB; have := quasiCompact hA; have := quasiCompact hB
  let sK := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let 𝒢 : Grp (Over (Spec (.of R))) := Grp.mk (𝓝A.X ⊗ 𝓝B.X)
  have hSepG : IsSeparated 𝒢.X.hom := MorphismProperty.comp_mem @IsSeparated
    (Limits.pullback.fst 𝓝A.X.hom 𝓝B.X.hom) 𝓝A.X.hom inferInstance inferInstance
  have hSmG : Smooth 𝒢.X.hom := instSmoothTensorOver 𝓝A.X 𝓝B.X
  have hLFTFG : LocallyOfFiniteType ((Over.pullback sK).obj 𝒢.X).hom := by
    have : LocallyOfFinitePresentation 𝒢.X.hom := inferInstance
    have : LocallyOfFiniteType 𝒢.X.hom := inferInstance
    exact inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd 𝒢.X.hom sK))
  let e₁Over := grpGenericFiberIsoOver eA; let e₂Over := grpGenericFiberIsoOver eB
  let μIso := Functor.Monoidal.μIso (Over.pullback sK) 𝓝A.X 𝓝B.X
  let eOver : (Over.pullback sK).obj (𝓝A.X ⊗ 𝓝B.X) ≅ (A.prod B).toOver :=
    μIso.symm ≪≫ (e₁Over ⊗ᵢ e₂Over) ≪≫ eqToIso (A.prod_toOver B).symm
  have hμ_one : η[(Over.pullback sK).obj (𝓝A.X ⊗ 𝓝B.X)] ≫ μIso.inv =
      η[(Over.pullback sK).obj 𝓝A.X ⊗ (Over.pullback sK).obj 𝓝B.X] := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, (Iso.inv_comp_eq _).mpr (Functor.Monoidal.μ_fst _ 𝓝A.X 𝓝B.X).symm]
      change Functor.LaxMonoidal.ε (Over.pullback sK) ≫ (Over.pullback sK).map η[𝓝A.X ⊗ 𝓝B.X] ≫
        (Over.pullback sK).map (fst 𝓝A.X 𝓝B.X) = _
      rw [← (Over.pullback sK).map_comp, IsMonHom.one_hom]; simp [Functor.obj.η_def]
    · rw [Category.assoc, (Iso.inv_comp_eq _).mpr (Functor.Monoidal.μ_snd _ 𝓝A.X 𝓝B.X).symm]
      change Functor.LaxMonoidal.ε (Over.pullback sK) ≫ (Over.pullback sK).map η[𝓝A.X ⊗ 𝓝B.X] ≫
        (Over.pullback sK).map (snd 𝓝A.X 𝓝B.X) = _
      rw [← (Over.pullback sK).map_comp, IsMonHom.one_hom]; simp [Functor.obj.η_def]
  have he_one : η[(Over.pullback sK).obj (𝓝A.X ⊗ 𝓝B.X)] ≫ eOver.hom = η[(A.prod B).toOver] := by
    simp only [eOver, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, eqToIso.hom, ← Category.assoc]
    rw [hμ_one]
    have htens : η[(Over.pullback sK).obj 𝓝A.X ⊗ (Over.pullback sK).obj 𝓝B.X] ≫
        (e₁Over.hom ⊗ₘ e₂Over.hom) = η[A.toOver ⊗ B.toOver] := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, tensorHom_fst, IsMonHom.one_hom_assoc, Functor.obj.η_def,
          IsMonHom.one_hom]; exact IsMonHom.one_hom eA.hom.hom.hom
      · simp only [Category.assoc, tensorHom_snd, IsMonHom.one_hom_assoc, Functor.obj.η_def,
          IsMonHom.one_hom]; exact IsMonHom.one_hom eB.hom.hom.hom
    rw [htens, ← cancel_mono (eqToHom (A.prod_toOver B)), Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id, prod_one]
  have he_inv_one : η[(A.prod B).toOver] ≫ eOver.inv =
      η[(Over.pullback sK).obj (𝓝A.X ⊗ 𝓝B.X)] := by rw [Iso.comp_inv_eq, he_one]
  have : IsMonHom eOver.symm.hom :=
    TauCeti.AlgebraicGeometry.isMonHom_of_one_hom eOver.inv he_inv_one
  let eGen : (Over.pullback sK).mapGrp.obj 𝒢 ≅ Grp.mk (A.prod B).toOver :=
    (Grp.mkIso' (G := (A.prod B).toOver) (H := (Over.pullback sK).obj (𝓝A.X ⊗ 𝓝B.X))
      eOver.symm).symm
  have hComm : IsCommMonObj 𝒢.X := by
    rw [isCommMonObj_iff_isMulCommutative]; intro W
    have hWA := (isCommMonObj_iff_isMulCommutative 𝓝A.X).mp inferInstance W
    have hWB := (isCommMonObj_iff_isMulCommutative 𝓝B.X).mp inferInstance W
    refine ⟨⟨fun f g ↦ CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩⟩
    · change ((IsMonHom.monoidHom (fst 𝓝A.X 𝓝B.X) W) (f * g) : W ⟶ 𝓝A.X) =
        (IsMonHom.monoidHom (fst 𝓝A.X 𝓝B.X) W) (g * f)
      rw [map_mul, map_mul]; exact hWA.is_comm.comm _ _
    · change ((IsMonHom.monoidHom (snd 𝓝A.X 𝓝B.X) W) (f * g) : W ⟶ 𝓝B.X) =
        (IsMonHom.monoidHom (snd 𝓝A.X 𝓝B.X) W) (g * f)
      rw [map_mul, map_mul]; exact hWB.is_comm.comm _ _
  refine ⟨eGen, hComm, hSmG, hSepG, MorphismProperty.comp_mem @QuasiCompact
    (Limits.pullback.fst 𝓝A.X.hom 𝓝B.X.hom) 𝓝A.X.hom inferInstance inferInstance, fun Y _ uK ↦ ?_⟩
  let p₁ := Hom.toOverHom (TauCeti.AlgebraicGeometry.AbelianVariety.prod.fst A B)
  let p₂ := Hom.toOverHom (TauCeti.AlgebraicGeometry.AbelianVariety.prod.snd A B)
  have hp₁ : p₁ = eqToHom (A.prod_toOver B) ≫ fst A.toOver B.toOver :=
    TauCeti.AlgebraicGeometry.AbelianVariety.prod.toOverHom_fst A B
  have hp₂ : p₂ = eqToHom (A.prod_toOver B) ≫ snd A.toOver B.toOver :=
    TauCeti.AlgebraicGeometry.AbelianVariety.prod.toOverHom_snd A B
  let u₁ : Y ⟶ 𝓝A.X := lift hA Y (uK ≫ p₁); let u₂ : Y ⟶ 𝓝B.X := lift hB Y (uK ≫ p₂)
  have heOver_fst : eOver.hom ≫ p₁ =
      (Over.pullback sK).map (fst 𝓝A.X 𝓝B.X) ≫ (grpGenericFiberIsoOver eA).hom := by
    simp only [eOver, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, eqToIso.hom, Category.assoc]
    rw [hp₁, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, tensorHom_fst, ← Category.assoc]
    exact congrArg (· ≫ _) ((Iso.inv_comp_eq _).mpr (Functor.Monoidal.μ_fst _ _ _).symm)
  have heOver_snd : eOver.hom ≫ p₂ =
      (Over.pullback sK).map (snd 𝓝A.X 𝓝B.X) ≫ (grpGenericFiberIsoOver eB).hom := by
    simp only [eOver, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, eqToIso.hom, Category.assoc]
    rw [hp₂, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, tensorHom_snd, ← Category.assoc]
    exact congrArg (· ≫ _) ((Iso.inv_comp_eq _).mpr (Functor.Monoidal.μ_snd _ _ _).symm)
  have heGen_hom : (grpGenericFiberIsoOver eGen).hom = eOver.hom := by
    simp only [grpGenericFiberIsoOver, Functor.mapIso_hom, Grp.forget_map]; rfl
  refine ⟨CartesianMonoidalCategory.lift u₁ u₂, ?_, fun u hu ↦ ?_⟩
  · dsimp only; rw [heGen_hom, ← cancel_mono (eqToHom (A.prod_toOver B))]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, ← hp₁, heOver_fst, ← Category.assoc,
        ← CategoryTheory.Functor.map_comp, CartesianMonoidalCategory.lift_fst, Category.assoc,
        ← hp₁]; exact lift_genericFiber hA Y _
    · rw [Category.assoc, Category.assoc, ← hp₂, heOver_snd, ← Category.assoc,
        ← CategoryTheory.Functor.map_comp, CartesianMonoidalCategory.lift_snd, Category.assoc,
        ← hp₂]; exact lift_genericFiber hB Y _
  · dsimp only at hu; rw [heGen_hom] at hu
    dsimp only [𝒢, sK] at u hu heOver_fst heOver_snd ⊢
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, eq_lift_iff hA, CategoryTheory.Functor.map_comp,
        Category.assoc, ← heOver_fst, ← hu, Category.assoc]
    · rw [CartesianMonoidalCategory.lift_snd, eq_lift_iff hB, CategoryTheory.Functor.map_comp,
        Category.assoc, ← heOver_snd, ← hu, Category.assoc]

end HasNeronMappingProperty

/-- Any two Néron models `𝓝₁, 𝓝₂` of an abelian variety `A` over `Spec R` are isomorphic in
`Grp (Over (Spec R))`. -/
theorem IsNeronModel.nonempty_iso {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {A : TauCeti.AlgebraicGeometry.AbelianVariety K} {𝓝₁ 𝓝₂ : Grp (Over (Spec (.of R)))}
    (h₁ : IsNeronModel R K A 𝓝₁) (h₂ : IsNeronModel R K A 𝓝₂) : Nonempty (𝓝₁ ≅ 𝓝₂) :=
  let ⟨_, h₁⟩ := h₁; let ⟨_, h₂⟩ := h₂; ⟨HasNeronMappingProperty.uniqueIso h₁ h₂⟩

/-- An abelian variety `A` over `K` has **semistable (semi-abelian) reduction** over a local ring
`R` (`R → K`) if `A` admits a Néron model `𝓝` over `Spec R` whose special-fiber identity component
`𝓝_k⁰` is a semi-abelian group scheme over `IsLocalRing.ResidueField R`. -/
@[expose]
def HasSemistableReduction (R K : Type u) [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) : Prop :=
  ∃ (𝓝 : Grp (Over (Spec (.of R)))) (h𝓝 : IsNeronModel R K A 𝓝),
    let _ : Smooth 𝓝.X.hom := h𝓝.choose_spec.smooth
    AlgebraicGeometry.IsSemiAbelianScheme (IsLocalRing.ResidueField R)
      (GroupScheme.specialFiberIdentityComponent 𝓝)

/-- Logical characterization of `AbelianVariety.HasSemistableReduction`. -/
@[grind =] theorem hasSemistableReduction_iff (R K : Type u) [CommRing R] [IsLocalRing R] [Field K]
    [Algebra R K] (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    HasSemistableReduction R K A ↔
      ∃ (𝓝 : Grp (Over (Spec (.of R)))) (h𝓝 : IsNeronModel R K A 𝓝),
        let _ : Smooth 𝓝.X.hom := h𝓝.choose_spec.smooth
        AlgebraicGeometry.IsSemiAbelianScheme (IsLocalRing.ResidueField R)
          (GroupScheme.specialFiberIdentityComponent 𝓝) := Iff.rfl

/-- The `0`-dimensional abelian variety `trivial K` has semistable reduction over every local ring
`R` equipped with an algebra map `R → K`. -/
theorem hasSemistableReduction_trivial (R K : Type u) [CommRing R] [IsLocalRing R] [Field K]
    [Algebra R K] :
    HasSemistableReduction R K (TauCeti.AlgebraicGeometry.AbelianVariety.trivial K) := by
  let 𝓝 := Grp.trivial (Over (Spec (.of R)))
  have h𝓝 : IsNeronModel R K (TauCeti.AlgebraicGeometry.AbelianVariety.trivial K) 𝓝 :=
    HasNeronMappingProperty.trivial R K
  let _ := h𝓝.choose_spec.smooth; let _ := h𝓝.choose_spec.isCommMonObj
  let k := IsLocalRing.ResidueField R; refine ⟨𝓝, h𝓝, ?_⟩
  let G₀ := GroupScheme.specialFiberIdentityComponent 𝓝
  let j0 := GroupScheme.specialFiberIdentityComponentι 𝓝
  have : IsIso (GroupScheme.specialFiberGrp 𝓝).X.hom := by
    change IsIso (Limits.pullback.snd (𝟙 (Spec (.of R)))
      (Spec.map (CommRingCat.ofHom (algebraMap R k)))); infer_instance
  let homeo := (Scheme.homeoOfIso (asIso (GroupScheme.specialFiberGrp 𝓝).X.hom)).symm
  have : ConnectedSpace (GroupScheme.specialFiberGrp 𝓝).X.left :=
    homeo.surjective.connectedSpace homeo.continuous
  have : IsIso j0 :=
    (TauCeti.GroupScheme.isIso_identityComponentι_iff_connectedSpace _).mpr inferInstance
  have : IsIso j0.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).map j0))
  have hzeroS : IsZero (GroupScheme.specialFiberGrp 𝓝) := by
    rw [IsZero.iff_id_eq_zero]; apply Grp.hom_ext
    exact Limits.IsTerminal.hom_ext (Limits.IsTerminal.ofIso Over.mkIdTerminal
      (Over.isoMk (asIso (GroupScheme.specialFiberGrp 𝓝).X.hom) (by simp)).symm) _ _
  have hzeroTriv : IsZero (Grp.mk (TauCeti.AlgebraicGeometry.AbelianVariety.trivial k).toOver) := by
    rw [IsZero.iff_id_eq_zero]; apply Grp.hom_ext; exact (isTerminalTrivialToOver k).hom_ext _ _
  let eIso := IsZero.iso hzeroTriv (hzeroS.of_iso (asIso j0))
  obtain ⟨_, _, _, r, B, j, π, hcomm, hjC, hπS, ⟨hlim⟩⟩ :=
    AlgebraicGeometry.isSemiAbelianScheme_of_abelianVariety
      (TauCeti.AlgebraicGeometry.AbelianVariety.trivial k)
  have hSm' : Smooth G₀.X.hom := by
    have : IsIso j0.hom.hom.left := inferInstanceAs (IsIso ((Grp.forget _ ⋙ Over.forget _).map j0))
    have : Smooth j0.hom.hom.left :=
      @instSmoothOfIsOpenImmersion _ _ _ (@IsOpenImmersion.of_isIso _ _ _ inferInstance)
    rw [j0.hom.hom.w.symm]; exact MorphismProperty.comp_mem @Smooth _ _ inferInstance inferInstance
  have hComm' : IsCommMonObj G₀.X :=
    { mul_comm := (cancel_mono j0.hom.hom).mp <| by
        have hm := IsMonHom.mul_hom (f := j0.hom.hom)
        rw [Category.assoc, hm, ← BraidedCategory.braiding_naturality_assoc,
          IsCommMonObj.mul_comm, ← hm] }
  let s := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  let eΩ : AlgebraicGeometry.baseChangeAlgClosureGrp k
        (Grp.mk (TauCeti.AlgebraicGeometry.AbelianVariety.trivial k).toOver) ≅
      AlgebraicGeometry.baseChangeAlgClosureGrp k G₀ := (Over.pullback s).mapGrp.mapIso eIso
  have hcomm' : (j ≫ eΩ.hom) ≫ (eΩ.inv ≫ π) = 0 := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, hcomm]
  refine ⟨hSm', TauCeti.GroupScheme.geometricallyConnected_identityComponent _, hComm', r, B,
    j ≫ eΩ.hom, eΩ.inv ≫ π, hcomm', ?_, ?_, ?_⟩
  · change IsClosedImmersion (j.hom.hom.left ≫ eΩ.hom.hom.hom.left)
    have : IsIso eΩ.hom.hom.hom.left :=
      inferInstanceAs (IsIso ((Grp.forget _ ⋙ Over.forget _).map eΩ.hom))
    exact @IsClosedImmersion.comp _ _ _ j.hom.hom.left eΩ.hom.hom.hom.left hjC inferInstance
  · change Function.Surjective (eΩ.inv.hom.hom.left ≫ π.hom.hom.left)
    have : IsIso eΩ.inv.hom.hom.left :=
      inferInstanceAs (IsIso ((Grp.forget _ ⋙ Over.forget _).map eΩ.inv))
    exact hπS.comp (ConcreteCategory.bijective_of_isIso
      (Scheme.forgetToTop.map eΩ.inv.hom.hom.left)).surjective
  · have hzeroDom : IsZero (AlgebraicGeometry.baseChangeAlgClosureGrp k
        (Grp.mk (TauCeti.AlgebraicGeometry.AbelianVariety.trivial k).toOver)) := by
      rw [IsZero.iff_id_eq_zero]; apply Grp.hom_ext
      exact ((isTerminalTrivialToOver k).isTerminalObj (Over.pullback s)).hom_ext _ _
    have hzeroSrc : IsZero (AlgebraicGeometry.torusPower (AlgebraicClosure k) r) :=
      have : Mono π := ⟨fun f₁ f₂ _ ↦ hzeroDom.eq_of_tgt f₁ f₂⟩
      KernelFork.IsLimit.isZero_of_mono hlim
    have : Mono (eΩ.inv ≫ π) := ⟨fun f₁ f₂ _ ↦ (hzeroDom.of_iso eΩ.symm).eq_of_tgt f₁ f₂⟩
    exact ⟨KernelFork.IsLimit.ofMonoOfIsZero (KernelFork.ofι (j ≫ eΩ.hom) hcomm')
      inferInstance hzeroSrc⟩

end AlgebraicGeometry.AbelianVariety

namespace AlgebraicGeometry

/-- Canonical integral `ℤ`-scheme `𝔸¹_ℤ = Spec ℤ[X] ⟶ Spec ℤ` in `Over (Spec ℤ)`. -/
@[expose]
def affineLineOverInt : Over (Spec (.of ℤ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))))

/-- `affineLineOverInt` is an integral model of its own generic fiber over `ℚ`. -/
theorem isIntegralModel_affineLineOverInt :
    IsIntegralModel ℤ ℚ
      (TauCeti.genericFiber ℤ ℚ affineLineOverInt.hom).hom affineLineOverInt := by
  let π := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))
  have : IsAffineHom π := isAffineHom_of_isAffine _
  exact ⟨inferInstanceAs (Flat π), inferInstanceAs (LocallyOfFinitePresentation π),
    quasiCompact_iff_forall_isAffineOpen.mpr fun _ hU ↦ (hU.preimage π).isCompact,
    inferInstanceAs (QuasiSeparated π), ⟨Over.isoMk (Iso.refl _) (Category.id_comp _)⟩⟩

/-- **Hypothesis-sharpness witness for properness in the Néron mapping property**: for the affine
line `𝔸¹_ℤ = Spec ℤ[X]` over `Spec ℤ` (which is smooth, separated, and of finite presentation,
whose generic fiber `𝔸¹_ℚ` fails properness), restriction from integral `ℤ`-sections to generic
`ℚ`-sections is not surjective (`1 / 2 ∈ ℚ` admits no integral lift). -/
theorem not_surjective_affineLine_integralSections_int :
    let eGen : TauCeti.genericFiber ℤ ℚ affineLineOverInt.hom ≅
        Over.mk (TauCeti.genericFiber ℤ ℚ affineLineOverInt.hom).hom :=
      Over.isoMk (Iso.refl _) (Category.id_comp _)
    ¬ Function.Surjective
      (fun s : 𝟙_ (Over (Spec (.of ℤ))) ⟶ affineLineOverInt ↦
        (⟨sectionToGenericPoint affineLineOverInt eGen s,
          sectionToGenericPoint_comp_toK affineLineOverInt eGen s⟩ :
          {u : Spec (.of ℚ) ⟶ (TauCeti.genericFiber ℤ ℚ affineLineOverInt.hom).left //
            u ≫ (TauCeti.genericFiber ℤ ℚ affineLineOverInt.hom).hom = 𝟙 (Spec (.of ℚ))})) := by
  intro eGen hsurj
  let πℤ := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))
  let evHalf : Polynomial ℤ →+* ℚ := Polynomial.eval₂RingHom (algebraMap ℤ ℚ) (1 / 2 : ℚ)
  have hevSpec : Spec.map (CommRingCat.ofHom evHalf) ≫ πℤ =
      𝟙 (Spec (.of ℚ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)) := by
    rw [Category.id_comp, ← Spec.map_comp]; congr 1; ext n; simp [evHalf]
  let uℚ : Spec (.of ℚ) ⟶ (TauCeti.genericFiber ℤ ℚ affineLineOverInt.hom).left :=
    Limits.pullback.lift (Spec.map (CommRingCat.ofHom evHalf)) (𝟙 (Spec (.of ℚ))) hevSpec
  obtain ⟨s, hsec⟩ := hsurj ⟨uℚ, Limits.pullback.lift_snd _ _ _⟩
  have hsec' : sectionToGenericPoint affineLineOverInt eGen s = uℚ := congrArg Subtype.val hsec
  let φℤ : Polynomial ℤ →+* ℤ := (Scheme.Spec.preimage s.left).unop.hom
  have hs_map : s.left = Spec.map (CommRingCat.ofHom φℤ) := (Scheme.Spec.map_preimage s.left).symm
  have hι : sectionToGenericPoint affineLineOverInt eGen s ≫
      TauCeti.genericFiberι ℤ ℚ affineLineOverInt.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)) ≫ s.left := by
    let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))
    let toMk : affineLineOverInt ⟶ Over.mk affineLineOverInt.hom :=
      Over.homMk (𝟙 affineLineOverInt.left) (Category.id_comp affineLineOverInt.hom)
    dsimp only [sectionToGenericPoint, eGen]; simp only [Over.comp_left]
    change ((Functor.LaxMonoidal.ε F).left ≫ (F.map (s ≫ toMk)).left ≫ 𝟙 _) ≫
        TauCeti.genericFiberι ℤ ℚ affineLineOverInt.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)) ≫ s.left
    rw [Category.assoc, Category.assoc, Category.id_comp]
    have hw : (Functor.LaxMonoidal.ε F).left ≫ Limits.pullback.snd (𝟙 (Spec (.of ℤ)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) = 𝟙 (Spec (.of ℚ)) :=
      Over.w (Functor.LaxMonoidal.ε F)
    have hfst : (F.map (s ≫ toMk)).left ≫ TauCeti.genericFiberι ℤ ℚ affineLineOverInt.hom =
        Limits.pullback.fst (𝟙 (Spec (.of ℤ))) (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) ≫
          (s ≫ toMk).left := Limits.pullback.lift_fst _ _ _
    rw [hfst, show (s ≫ toMk).left = s.left by simp [toMk], ← Category.assoc]; congr 1
    rw [← Category.comp_id (Limits.pullback.fst _ _), Limits.pullback.condition, ← Category.assoc,
      hw]; exact Category.id_comp _
  have heqSpec : Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)) ≫ Spec.map (CommRingCat.ofHom φℤ) =
      Spec.map (CommRingCat.ofHom evHalf) := by
    rw [← hs_map]; change Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)) ≫ s.left = _
    rw [← hι, hsec']; exact Limits.pullback.lift_fst _ _ _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at heqSpec
  have hring' : (algebraMap ℤ ℚ).comp φℤ = evHalf :=
    CommRingCat.Hom.ext_iff.mp (Quiver.Hom.op_inj (Scheme.Spec.map_injective heqSpec))
  have hX := RingHom.congr_fun hring' Polynomial.X
  simp only [RingHom.coe_comp, Function.comp_apply, evHalf, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X, eq_intCast] at hX
  have h2 : (2 * φℤ Polynomial.X : ℤ) = 1 := by
    exact_mod_cast (by push_cast; linarith : ((2 * φℤ Polynomial.X : ℤ) : ℚ) = 1)
  omega

end AlgebraicGeometry

/-! ### 5. Existence of Néron models and the Néron–Ogg–Shafarevich criterion -/

namespace ValuationSubring

section

variable (R K : Type*) {L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [Field L] [Algebra K L]

/-- A valuation subring `B` of an extension field `L` of `K` **dominates** a discrete valuation
ring `R` (`R → K`) if `B ∩ K` coincides with the image of `R` in `K` and the maximal ideal of `R`
maps into the maximal ideal of `B`. -/
@[expose]
def DominatesDVR (B : ValuationSubring L) : Prop :=
  (∀ x : K, algebraMap K L x ∈ B ↔ ∃ r : R, algebraMap R K r = x) ∧
    ∀ r ∈ IsLocalRing.maximalIdeal R, ∀ hr : algebraMap K L (algebraMap R K r) ∈ B,
      (⟨algebraMap K L (algebraMap R K r), hr⟩ : B) ∈ IsLocalRing.maximalIdeal B

/-- Logical characterization of `PaperLib.ValuationSubring.DominatesDVR`. -/
@[grind =] theorem dominatesDVR_iff (B : ValuationSubring L) :
    DominatesDVR R K B ↔
      (∀ x : K, algebraMap K L x ∈ B ↔ ∃ r : R, algebraMap R K r = x) ∧
        ∀ r ∈ IsLocalRing.maximalIdeal R, ∀ hr : algebraMap K L (algebraMap R K r) ∈ B,
          (⟨algebraMap K L (algebraMap R K r), hr⟩ : B) ∈ IsLocalRing.maximalIdeal B := Iff.rfl

end

/-- Every discrete valuation ring `R` with fraction field `K` is dominated by at least one
valuation subring `B` of any field extension `L / K` (in particular `L = AlgebraicClosure K`). -/
theorem exists_dominatesDVR (R K L : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] :
    ∃ B : ValuationSubring L, DominatesDVR R K B := by
  let f : R →+* L := (algebraMap K L).comp (algebraMap R K)
  have hf : Function.Injective f :=
    (RingHom.injective (algebraMap K L)).comp (IsFractionRing.injective R K)
  let e : R ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let _ : IsLocalRing f.range := e.isLocalRing
  obtain ⟨B, hAB⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk f.range)
  obtain ⟨hsub, hlocHom⟩ := LocalSubring.le_def.mp hAB
  have nonunit_map {r : R} (hr : ¬ IsUnit r) (hu : IsUnit (⟨f r, hsub ⟨r, rfl⟩⟩ : B)) : False :=
    hr (by simpa [e] using (hlocHom.map_nonunit (e r) hu).map e.symm.toRingHom)
  refine ⟨B, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ hsub ⟨r, rfl⟩⟩, fun r hr _ ↦ ?_⟩
  · by_contra hno
    have hx_ne : x ≠ 0 := fun h0 ↦ hno ⟨0, by simp [h0]⟩
    rcases (ValuationRing.iff_isInteger_or_isInteger R K).mp inferInstance x with h1 | ⟨r, hr_eq⟩
    · exact hno h1
    · have hrm : ¬ IsUnit r := by
        rintro ⟨u, rfl⟩; refine hno ⟨(u⁻¹ : Rˣ), ?_⟩
        apply mul_left_cancel₀ (fun h0 ↦ u.ne_zero (IsFractionRing.injective R K
          (h0.trans (map_zero _).symm)))
        rw [← map_mul, Units.mul_inv, map_one, hr_eq]; exact (inv_mul_cancel₀ hx_ne).symm
      have hrm_B : (⟨f r, hsub ⟨r, rfl⟩⟩ : B) ∈ IsLocalRing.maximalIdeal B :=
        (IsLocalRing.mem_maximalIdeal _).mpr (nonunit_map hrm)
      exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top (Ideal.eq_top_of_isUnit_mem _ hrm_B
        (isUnit_iff_exists_inv.mpr ⟨⟨algebraMap K L x, hx⟩, by ext; simp [f, hr_eq, hx_ne]⟩))
  · exact (IsLocalRing.mem_maximalIdeal _).mpr
      (nonunit_map ((IsLocalRing.mem_maximalIdeal _).mp hr))

end ValuationSubring

namespace AlgebraicGeometry.AbelianVariety

open TauCeti.AlgebraicGeometry (AbelianVariety)
open TauCeti.AlgebraicGeometry.AbelianVariety

/-- **Existence of Néron models over Dedekind domains** (A. Néron 1964, *Modèles minimaux des
variétés abéliennes sur les corps locaux et globaux*, Publ. Math. IHÉS 21, 5–128; S. Bosch,
W. Lütkebohmert, and M. Raynaud 1990, *Néron Models*, Ergebnisse der Mathematik und ihrer
Grenzgebiete 21, Springer, Theorem 1.4/3): every abelian variety `A` over the fraction field `K` of
a Dedekind domain `R` admits a Néron model `𝓝 : Grp (Over (Spec R))`. -/
megatheorem exists_neronModel (R K : Type u) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (A : AbelianVariety K) :
    ∃ 𝓝 : Grp (Over (Spec (.of R))), IsNeronModel R K A 𝓝

/-- Chosen **canonical Néron model** `𝓝 : Grp (Over (Spec R))` of an abelian variety `A` over the
fraction field `K` of a Dedekind domain `R` (unique up to canonical group-scheme isomorphism by
`IsNeronModel.nonempty_iso`). -/
@[megatheorem_corollary]
def neronModel (R K : Type u) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (A : AbelianVariety K) : Grp (Over (Spec (.of R))) :=
  (exists_neronModel R K A).choose

/-- `neronModel R K A` satisfies `IsNeronModel R K`. -/
@[megatheorem_corollary]
theorem isNeronModel_neronModel (R K : Type u) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (A : AbelianVariety K) :
    IsNeronModel R K A (neronModel R K A) :=
  (exists_neronModel R K A).choose_spec

/-- The **Néron Hodge invertible sheaf** `ω_{𝓝(A) / R}` on `Spec R` attached to the Néron model of
an abelian variety `A` over the fraction field `K` of a Dedekind domain `R`. -/
@[megatheorem_corollary]
def neronHodgeBundle (R K : Type u) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (A : AbelianVariety K) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf (Spec (.of R)) :=
  let _ : Smooth (neronModel R K A).X.hom := (isNeronModel_neronModel R K A).choose_spec.smooth
  GroupScheme.hodgeBundle (neronModel R K A)

/-- Unfolding formula for `neronHodgeBundle`. -/
@[megatheorem_corollary] theorem neronHodgeBundle_def (R K : Type u) [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (A : AbelianVariety K) :
    neronHodgeBundle R K A =
      let _ : Smooth (neronModel R K A).X.hom := (isNeronModel_neronModel R K A).choose_spec.smooth
      GroupScheme.hodgeBundle (neronModel R K A) := by rfl

/-- **Néron–Ogg–Shafarevich criterion for good reduction of abelian varieties** (J.-P. Serre and
J. Tate 1968, *Good reduction of abelian varieties*, Ann. of Math. (2) 88, 492–517, Theorem 1;
S. Bosch, W. Lütkebohmert, and M. Raynaud 1990, *Néron Models*, Theorem 7.4/5): over a discrete
valuation ring `R` with perfect residue field `k` and fraction field `K`, for any prime `ℓ`
invertible in `k` and any valuation subring `B` of `AlgebraicClosure K` dominating `R`, an abelian
variety `A / K` has good reduction over `R` if and only if the inertia subgroup
`B.inertiaSubgroup K` acts trivially on the `ℓ`-adic Tate module `T_ℓ(A)`. -/
megatheorem neron_ogg_shafarevich (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [PerfectField (IsLocalRing.ResidueField R)] [Field K]
    [Algebra R K] [IsFractionRing R K] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : IsLocalRing.ResidueField R) ≠ 0)
    (B : ValuationSubring (AlgebraicClosure K)) (hB : PaperLib.ValuationSubring.DominatesDVR R K B)
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    HasGoodReduction R K A ↔
      ∀ σ : B.decompositionSubgroup K, σ ∈ B.inertiaSubgroup K →
        galoisTateRepresentation ℓ A (AlgebraicClosure K)
          (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) = 1

/-- **Independence of the auxiliary prime `ℓ` in the Néron–Ogg–Shafarevich criterion**: for any two
primes `ℓ₁, ℓ₂` invertible in the perfect residue field of a discrete valuation ring `R`, inertia
acts trivially on `T_{ℓ₁}(A)` if and only if it acts trivially on `T_{ℓ₂}(A)`. -/
@[megatheorem_corollary] theorem unramified_tate_iff_of_prime_ne_char {R K : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [PerfectField (IsLocalRing.ResidueField R)] [Field K]
    [Algebra R K] [IsFractionRing R K] {ℓ₁ ℓ₂ : ℕ} [Fact ℓ₁.Prime] [Fact ℓ₂.Prime]
    (hℓ₁ : (ℓ₁ : IsLocalRing.ResidueField R) ≠ 0) (hℓ₂ : (ℓ₂ : IsLocalRing.ResidueField R) ≠ 0)
    {B : ValuationSubring (AlgebraicClosure K)} (hB : PaperLib.ValuationSubring.DominatesDVR R K B)
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    (∀ σ : B.decompositionSubgroup K, σ ∈ B.inertiaSubgroup K →
        galoisTateRepresentation ℓ₁ A (AlgebraicClosure K)
          (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) = 1) ↔
      (∀ σ : B.decompositionSubgroup K, σ ∈ B.inertiaSubgroup K →
        galoisTateRepresentation ℓ₂ A (AlgebraicClosure K)
          (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) = 1) := by
  rw [← neron_ogg_shafarevich R K ℓ₁ hℓ₁ B hB A, ← neron_ogg_shafarevich R K ℓ₂ hℓ₂ B hB A]

/-- **Unconditional dimension-zero base case of Néron–Ogg–Shafarevich** (proved under standard Lean
axioms without megatheorems): for `A = trivial K`, both `HasGoodReduction R K` and triviality
of the Galois action on `T_ℓ(trivial K)` hold over every ring `R` and prime `ℓ`. -/
theorem neron_ogg_shafarevich_trivial (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (ℓ : ℕ) [Fact ℓ.Prime] (B : ValuationSubring (AlgebraicClosure K)) :
    HasGoodReduction R K (TauCeti.AlgebraicGeometry.AbelianVariety.trivial K) ∧
      ∀ σ : B.decompositionSubgroup K, σ ∈ B.inertiaSubgroup K →
        galoisTateRepresentation ℓ (TauCeti.AlgebraicGeometry.AbelianVariety.trivial K)
          (AlgebraicClosure K) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) = 1 := by
  refine ⟨hasGoodReduction_trivial R K, fun σ _ ↦ ?_⟩; ext1 x
  have hsubP : Subsingleton (PointGroup (TauCeti.AlgebraicGeometry.AbelianVariety.trivial K)
      (specOver K (AlgebraicClosure K))) :=
    ⟨fun _ _ ↦ PointGroup.ext ((isTerminalTrivialToOver K).hom_ext _ _)⟩
  exact TauCeti.TateModule.ext fun _ ↦ Subtype.ext (hsubP.elim _ _)

/-- Unramifiedness of the `ℓ`-adic Tate representation is invariant under `K`-isomorphism of
abelian varieties (proved under standard Lean axioms without megatheorems). -/
theorem unramified_tate_iff_of_iso {K : Type u} [Field K] (ℓ : ℕ) [Fact ℓ.Prime]
    (L : Type u) [Field L] [Algebra K L] (S : Set (L ≃ₐ[K] L))
    {A B : TauCeti.AlgebraicGeometry.AbelianVariety K} (e : A ≅ B) :
    (∀ σ ∈ S, galoisTateRepresentation ℓ A L σ = 1) ↔
      (∀ σ ∈ S, galoisTateRepresentation ℓ B L σ = 1) := by
  have step : ∀ {X Y : TauCeti.AlgebraicGeometry.AbelianVariety K}, (X ≅ Y) →
      (∀ σ ∈ S, galoisTateRepresentation ℓ X L σ = 1) →
      (∀ σ ∈ S, galoisTateRepresentation ℓ Y L σ = 1) := fun {X Y} i hX σ hσ ↦ by
    ext1 y
    have hinv : tateIntertwiningMap ℓ L i.hom (tateIntertwiningMap ℓ L i.inv y) = y := by
      rw [← Representation.IntertwiningMap.comp_apply, ← tateIntertwiningMap_comp, i.inv_hom_id,
        tateIntertwiningMap_id]; rfl
    have hact := LinearMap.congr_fun ((tateIntertwiningMap ℓ L i.hom).isIntertwining' σ)
      (tateIntertwiningMap ℓ L i.inv y)
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
      hX σ hσ, one_apply_eq_self] at hact
    calc galoisTateRepresentation ℓ Y L σ y
        = galoisTateRepresentation ℓ Y L σ
            (tateIntertwiningMap ℓ L i.hom (tateIntertwiningMap ℓ L i.inv y)) := by rw [hinv]
      _ = tateIntertwiningMap ℓ L i.hom (tateIntertwiningMap ℓ L i.inv y) := hact.symm
      _ = y := hinv
  exact ⟨step e, step e.symm⟩

private lemma exists_rat_loc_three_witness (ℓ : ℕ) (hℓ3 : (ℓ : ZMod 3) ≠ 0)
    (d : ℕ) (hd : d ≠ 0) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : PerfectField (IsLocalRing.ResidueField R)) (_ : Algebra R ℚ) (_ : IsFractionRing R ℚ)
      (_ : (ℓ : IsLocalRing.ResidueField R) ≠ 0)
      (B : ValuationSubring (AlgebraicClosure ℚ)) (_ : PaperLib.ValuationSubring.DominatesDVR R ℚ B)
      (A : AbelianVariety ℚ),
      A.dim = (d : WithBot ℕ∞) ∧ Nontrivial A.toScheme ∧ HasGoodReduction R ℚ A := by
  have h3p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  let v3 : IsDedekindDomain.HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(3 : ℤ)}, (Ideal.span_singleton_prime h3p.ne_zero).mpr h3p, by simp⟩
  let v := IsDedekindDomain.HeightOneSpectrum.comap Rat.ringOfIntegersEquiv.toRingHom
    Rat.ringOfIntegersEquiv.surjective v3
  let _ : v.asIdeal.IsMaximal := v.isMaximal; let R := Localization.AtPrime v.asIdeal
  let _ : IsDiscreteValuationRing R :=
    IsDedekindDomain.HeightOneSpectrum.isDiscreteValuationRing_localizationAtPrime v
  have hv_eq : v.asIdeal = Ideal.comap Rat.ringOfIntegersEquiv.toRingHom v3.asIdeal :=
    IsDedekindDomain.HeightOneSpectrum.comap_asIdeal _ _ _
  let eRes : ZMod 3 ≃+* IsLocalRing.ResidueField R :=
    ((Int.quotientSpanNatEquivZMod 3).symm.trans
      (Ideal.quotientEquiv v.asIdeal v3.asIdeal Rat.ringOfIntegersEquiv
        (by rw [hv_eq]; exact (Ideal.map_comap_of_surjective _
          Rat.ringOfIntegersEquiv.surjective _).symm)).symm).trans
      (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal R).toRingEquiv
  let _ := Finite.of_equiv (ZMod 3) eRes.toEquiv
  let _ : PerfectField (IsLocalRing.ResidueField R) := PerfectField.ofFinite
  have hℓR : (ℓ : IsLocalRing.ResidueField R) ≠ 0 := fun h0 ↦
    hℓ3 (by simpa using congrArg eRes.symm h0)
  have hv2 : (2 : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := fun hmem ↦ by
    rw [hv_eq, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_ofNat] at hmem
    have : (3 : ℤ) ∣ 2 := Ideal.mem_span_singleton.mp hmem; omega
  obtain ⟨E, hdim, _, hgood⟩ := exists_rat_elliptic_goodReduction_away_from_two
  have hdim_d : (pow E d).dim = (d : WithBot ℕ∞) := by
    rw [dim_pow, hdim, nsmul_eq_mul, _root_.mul_one]
  have hnt_d : Nontrivial (pow E d).toScheme := by
    rw [← not_subsingleton_iff_nontrivial]; intro hsub
    have h0 : (pow E d).dim = 0 := by
      rw [dim_def, TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton]; exact hsub
    rw [hdim_d] at h0; exact hd (by exact_mod_cast h0)
  obtain ⟨B, hB⟩ := PaperLib.ValuationSubring.exists_dominatesDVR R ℚ (AlgebraicClosure ℚ)
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hℓR, B, hB, pow E d, hdim_d, hnt_d, (hgood v hv2).pow d⟩

example : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
    (_ : PerfectField (IsLocalRing.ResidueField R)) (_ : Algebra R ℚ) (_ : IsFractionRing R ℚ)
    (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : (ℓ : IsLocalRing.ResidueField R) ≠ 0)
    (B : ValuationSubring (AlgebraicClosure ℚ)) (_ : PaperLib.ValuationSubring.DominatesDVR R ℚ B)
    (A : AbelianVariety ℚ), A.dim = 1 ∧ Nontrivial A.toScheme ∧ HasGoodReduction R ℚ A :=
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let ⟨R, _, _, _, _, _, _, h2, B, hB, A, hdim, hnt, hgood⟩ :=
    exists_rat_loc_three_witness 2 (by decide) 1 one_ne_zero
  ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    2, inferInstance, h2, B, hB, A, hdim, hnt, hgood⟩

example : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
    (_ : PerfectField (IsLocalRing.ResidueField R)) (_ : Algebra R ℚ) (_ : IsFractionRing R ℚ)
    (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : (ℓ : IsLocalRing.ResidueField R) ≠ 0)
    (B : ValuationSubring (AlgebraicClosure ℚ)) (_ : PaperLib.ValuationSubring.DominatesDVR R ℚ B)
    (A : AbelianVariety ℚ), A.dim = 2 ∧ Nontrivial A.toScheme ∧ HasGoodReduction R ℚ A :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let ⟨R, _, _, _, _, _, _, h5, B, hB, A, hdim, hnt, hgood⟩ :=
    exists_rat_loc_three_witness 5 (by decide) 2 (by decide)
  ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    5, inferInstance, h5, B, hB, A, hdim, hnt, hgood⟩

end AlgebraicGeometry.AbelianVariety

end PaperLib
