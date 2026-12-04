/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import PaperLib.AlgebraicTopology.Cohomology.EvenRing
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharLift
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCohom
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.StageBundleHomotopy

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
import TauCeti.AlgebraicTopology.ClassifyingSpace.Exponent
import TauCeti.AlgebraicTopology.ClassifyingSpace.FiniteCyclic
import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Singular.Kunneth.Sequence

/-!
# Diagonal Torus Chern Splitting and Odd Integral Cohomology Killing

Provides the self-contained diagonal torus cohomology and odd-killing foundations needed for the
unitary Brauer lift without importing `TauCeti.AlgebraicTopology.Cohomology.WeakHomotopyEquivalence`
(which conflicts under non-module `importAll` loading with
`PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead`):

1. Ring-homomorphism reduction `evenSingularCohomologyRingIntToRing`, cyclic singular cohomology
   finiteness and odd integral vanishing (`finrank_singularCohomology_cyclic`,
   `finite_singularCohomology_cyclic`, `subsingleton_singularCohomology_cyclic_odd_int`), and
   coordinate Chern generators (`torusSingT`, `torusSingTInt`, `torusSingEvenT`).
2. Faithful circle-valued Brauer character `brauerCircleChar`, diagonal unitary representation
   `unitaryDiagTorus`, and exact Whitney-sum Chern pullback formulas
   (`singularCohomologyMap_unitaryDiagTorus_buChernClass`,
   `singularCohomologyIntToRing_unitaryDiagTorus_buChernClass`).
3. Finite field extension existence (`exists_finiteField_ext_card_pow`), torus functoriality
   (`torusMapOfRingHom`), and odd integral cohomology killing on diagonal tori over finite field
   extensions (`exists_finiteField_ext_torus_oddCohomology_zero`).

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, doi:10.2307/1970825.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory CategoryTheory.Abelian Limits Matrix Module
  MonoidalCategory CartesianMonoidalCategory Set Topology TauCeti
open TauCeti.finiteGrassmannian
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharHom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharLift
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.StageBundleHomotopy
open scoped BigOperators DirectSum ZeroObject

namespace PaperLib.Algebra.KTheory.QuillenFiniteField.BrauerLiftBase

local notation "mZ" => intUnitMod
attribute [local instance high] ModuleCat.instLinear

/-! ### Section 1: Circle Characters, Ring Reduction, and Torus Coordinate Generators -/

section CyclicAndTorusGenerators

/-- One-dimensional unitary representation `C →* U(1)` attached to `χ : C →* Circle`. -/
@[expose] def circleOneDim {C : Type*} [Group C] (χ : C →* Circle) :
    C →* Matrix.unitaryGroup (Fin 1) ℂ where
  toFun c := ⟨Matrix.diagonal fun _ ↦ (χ c : ℂ), by
    rw [Matrix.diagonal_mem_unitary]
    refine Pi.mem_unitary_iff.mpr fun _ ↦ ?_
    rw [Unitary.mem_iff, Complex.star_def, Complex.conj_mul', Complex.mul_conj', Circle.norm_coe]
    simp⟩
  map_one' := Subtype.ext <| by ext i j; fin_cases i; fin_cases j; simp
  map_mul' a b := Subtype.ext <| by simp [Matrix.diagonal_mul_diagonal]

/-- Integral first Chern class `c₁(χ) ∈ H²(BC; ℤ)` of a circle character `χ : C →* Circle`. -/
@[expose] def cyclicLineChern {C : Type} [Group C] (χ : C →* Circle) :
    (TopCat.of (classifyingSpace C)).singularCohomology mZ ℤ mZ 2 :=
  TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    (TopCat.ofHom (classifyingMapOfUnitary (circleOneDim χ))) 2 (buChernClass 1)

/-- Ring-coefficient first Chern class `c₁(χ)_R ∈ H²(BC; R)` of `χ : C →* Circle`. -/
@[expose] def cyclicLineChernMod {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R] :
    (TopCat.of (classifyingSpace C)).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) 2 :=
  singularCohomologyIntToRing (TopCat.of (classifyingSpace C)) R 2 (cyclicLineChern χ)

/-- Explicit unfolding of `cyclicLineChernMod` as `singularCohomologyIntToRing` of
`cyclicLineChern`. -/
@[simp] theorem cyclicLineChernMod_eq {C : Type} [Group C] (χ : C →* Circle)
    (R : Type) [CommRing R] :
    cyclicLineChernMod χ R =
      singularCohomologyIntToRing (TopCat.of (classifyingSpace C)) R 2 (cyclicLineChern χ) := rfl

/-- Restricting `cyclicLineChern χ` along `classifyingStageIncl C M` recovers `firstChernLine`
of `unitaryStageGrassmann (circleOneDim χ) hM`. -/
theorem classifyingStageIncl_cyclicLineChern {C : Type} [Group C] (χ : C →* Circle)
    {M : ℕ} (hM : 1 ≤ M) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingStageIncl C M)) 2 (cyclicLineChern χ) =
      firstChernLine (unitaryStageGrassmann (circleOneDim χ) hM) := by
  change TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (classifyingStageIncl C M)) 2
      (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingMapOfUnitary (circleOneDim χ))) 2 (buChernClass 1)) = _
  rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp]
  have hEq : TopCat.ofHom (classifyingStageIncl C M) ≫
      TopCat.ofHom (classifyingMapOfUnitary (circleOneDim χ)) =
      TopCat.ofHom ((grassmannToComplexBU (Nat.le_mul_of_pos_left 1 hM)).comp
        (unitaryStageGrassmann (circleOneDim χ) hM)) :=
    TopCat.ext fun b ↦ (congrFun (congrArg DFunLike.coe
      (grassmannToComplexBU_comp_unitaryStageGrassmann (circleOneDim χ) hM)) b).symm
  rw [hEq]
  exact (singularCohomologyMap_comp_grassmannToComplexBU_buChernClass
      (Nat.le_mul_of_pos_left 1 hM) (unitaryStageGrassmann (circleOneDim χ) hM) 1).trans
    (chernClass_one_eq_firstChernLine _)

/-- Naturality of `cyclicLineChern` under precomposition with a group homomorphism. -/
theorem cyclicLineChern_comp {C₁ C₂ : Type} [Group C₁] [Group C₂] (χ : C₂ →* Circle)
    (φ : C₁ →* C₂) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom φ.classifyingSpaceMap) 2 (cyclicLineChern χ) =
      cyclicLineChern (χ.comp φ) := by
  have instIso : IsIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (classifyingStageIncl C₁ 4)) 2) :=
    isIso_singularCohomologyMap_classifyingStageIncl C₁ ℤ ℤ (M := 4) (q := 2) (by omega)
  apply (ModuleCat.mono_iff_injective (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    (TopCat.ofHom (classifyingStageIncl C₁ 4)) 2)).mp inferInstance
  have hsq : TopCat.ofHom (classifyingStageIncl C₁ 4) ≫ TopCat.ofHom φ.classifyingSpaceMap =
      TopCat.ofHom (classifyingStageMap φ 4) ≫ TopCat.ofHom (classifyingStageIncl C₂ 4) :=
    TopCat.ext fun b ↦ (congrFun (congrArg DFunLike.coe (classifyingStageIncl_comp_map φ 4)) b).symm
  rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp, hsq,
    TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply,
    classifyingStageIncl_cyclicLineChern χ (by omega),
    classifyingStageIncl_cyclicLineChern (χ.comp φ) (by omega), ← firstChernLine_comp]
  have hmap : (unitaryStageGrassmann (circleOneDim χ) (by omega : 1 ≤ 4)).comp
      (classifyingStageMap φ 4) = unitaryStageGrassmann (circleOneDim (χ.comp φ)) (by omega) := by
    have hcomp : circleOneDim (χ.comp φ) = (circleOneDim χ).comp φ := rfl
    rw [hcomp]; exact unitaryStageGrassmann_comp_map (circleOneDim χ) φ (by omega)
  rw [hmap]

private theorem singularCup_rightUnitor_unit_eq_leftUnitor (X : TopCat.{0}) (R : Type)
    [CommRing R] (p q n : ℕ) (h : p + q = n) :
    X.singularCup R (λ_ (𝟙_ (ModuleCat.{0} R))).inv (ρ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h =
      X.singularCup R (λ_ (𝟙_ (ModuleCat.{0} R))).inv (λ_ (𝟙_ (ModuleCat.{0} R))).hom p q n h :=
  TopCat.singularCup_rightUnitor_eq_leftUnitor X R p q n h

/-- `singularCohomologyIntToRing` preserves the degree-`0` unit class `singularCohomologyOne`. -/
theorem singularCohomologyIntToRing_one (X : TopCat.{0}) (R : Type) [CommRing R] :
    singularCohomologyIntToRing X R 0 (X.singularCohomologyOne ℤ) =
      X.singularCohomologyOne R := by
  let e := singularCohomologyRingVsIntEquiv X R 0
  apply e.injective
  have hcup := singularCohomologyRingVsIntEquiv_cup_intToRing X R (p := 0) (q := 0) (n := 0) rfl
    (X.singularCohomologyOne R) (X.singularCohomologyOne ℤ)
  rw [singularCup_rightUnitor_unit_eq_leftUnitor X R 0 0 0 rfl,
    X.singularCup_singularCohomologyOne_left R rfl] at hcup
  refine hcup.trans ?_
  rw [TopCat.singularCohomologyOne_def X ℤ]
  exact X.singularCup_constSingularCocycle_right ℤ (u := (λ_ mZ).inv) (e := 𝟙 mZ) (η := 𝟙 mZ)
    (by simp [unitors_inv_equal]) (by rw [whiskerLeft_id, Category.id_comp]) rfl
    (e (X.singularCohomologyOne R))

/-- Even-degree ring homomorphism `H^{2*}(X; ℤ) →+* H^{2*}(X; R)` lifting
`singularCohomologyIntToRing`. -/
@[expose] def evenSingularCohomologyRingIntToRing (X : TopCat.{0}) (R : Type) [CommRing R] :
    X.EvenSingularCohomologyRing ℤ →+* X.EvenSingularCohomologyRing R :=
  DirectSum.toSemiring
    (fun k ↦ (DirectSum.lof ℤ ℕ (X.EvenSingularCohomologyGrade R) k).toAddMonoidHom.comp
      (singularCohomologyIntToRing X R (2 * k)).toAddMonoidHom)
    (by
      change DirectSum.of (X.EvenSingularCohomologyGrade R) 0
          (singularCohomologyIntToRing X R 0 (X.singularCohomologyOne ℤ)) =
        DirectSum.of (X.EvenSingularCohomologyGrade R) 0 (X.singularCohomologyOne R)
      rw [singularCohomologyIntToRing_one])
    (fun {p q} a b ↦ by
      change DirectSum.of (X.EvenSingularCohomologyGrade R) (p + q)
          (singularCohomologyIntToRing X R (2 * (p + q))
            (X.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * p) (2 * q) (2 * (p + q))
              (Nat.mul_add 2 p q).symm a b)) =
        DirectSum.of (X.EvenSingularCohomologyGrade R) p
            (singularCohomologyIntToRing X R (2 * p) a) *
          DirectSum.of (X.EvenSingularCohomologyGrade R) q
            (singularCohomologyIntToRing X R (2 * q) b)
      rw [TopCat.evenSingularCohomologyRing_of_mul_of,
        ← singularCup_rightUnitor_unit_eq_leftUnitor X ℤ (2 * p) (2 * q) (2 * (p + q))
          (Nat.mul_add 2 p q).symm,
        singularCohomologyIntToRing_cup X R (Nat.mul_add 2 p q).symm a b,
        singularCup_rightUnitor_unit_eq_leftUnitor X R (2 * p) (2 * q) (2 * (p + q))
          (Nat.mul_add 2 p q).symm])

/-- Homogeneous evaluation of `evenSingularCohomologyRingIntToRing`. -/
@[simp] theorem evenSingularCohomologyRingIntToRing_of (X : TopCat.{0}) (R : Type) [CommRing R]
    (k : ℕ) (a : X.EvenSingularCohomologyGrade ℤ k) :
    evenSingularCohomologyRingIntToRing X R
        (DirectSum.of (X.EvenSingularCohomologyGrade ℤ) k a) =
      DirectSum.of (X.EvenSingularCohomologyGrade R) k
        (singularCohomologyIntToRing X R (2 * k) a) := by
  unfold evenSingularCohomologyRingIntToRing
  exact DirectSum.toSemiring_of
    (fun m ↦ (DirectSum.lof ℤ ℕ (X.EvenSingularCohomologyGrade R) m).toAddMonoidHom.comp
      (singularCohomologyIntToRing X R (2 * m)).toAddMonoidHom) _ _ k a

/-- Degree-`k` component of `evenSingularCohomologyRingIntToRing`. -/
theorem evenSingularCohomologyRingIntToRing_apply (X : TopCat.{0}) (R : Type) [CommRing R]
    (x : X.EvenSingularCohomologyRing ℤ) (k : ℕ) :
    evenSingularCohomologyRingIntToRing X R x k =
      singularCohomologyIntToRing X R (2 * k) (x k) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m a =>
    rw [evenSingularCohomologyRingIntToRing_of]
    by_cases hmk : m = k
    · subst hmk; simp
    · rw [DirectSum.of_eq_of_ne m k _ (Ne.symm hmk), DirectSum.of_eq_of_ne m k _ (Ne.symm hmk),
        map_zero]
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]

/-- For every finite cyclic group `C` and prime `ℓ ∣ |C|`, `H^n(BC; ZMod ℓ)` is `1`-dimensional
over `ZMod ℓ` in every degree `n`. -/
theorem finrank_singularCohomology_cyclic {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C) (n : ℕ) :
    Module.finrank (ZMod ℓ)
      ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) n) = 1 := by
  have instFin : Fintype C := Fintype.ofFinite C
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have hcard : (Nat.card C : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff (Nat.card C) ℓ).mpr hℓ
  let e1 := (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology
    (ZMod ℓ) C (ZMod ℓ) n).toLinearEquiv
  rw [e1.finrank_eq]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := (two_mul m).symm
    rw [h2m, (cyclicCohomologyEvenEquiv (ZMod ℓ) g hg hcard m).finrank_eq, Module.finrank_self]
  · rw [(cyclicCohomologyOddEquiv (ZMod ℓ) g hg hcard m).finrank_eq, Module.finrank_self]

/-- For every finite cyclic group `C` and prime `ℓ ∣ |C|`, `H^n(BC; ZMod ℓ)` is finite-dimensional
over `ZMod ℓ`. -/
theorem finite_singularCohomology_cyclic {C : Type} [CommGroup C] [Finite C] [IsCyclic C]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ∣ Nat.card C) (n : ℕ) :
    Module.Finite (ZMod ℓ)
      ((TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (ZMod ℓ) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) n) := by
  have instFin : Fintype C := Fintype.ofFinite C
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have hcard : (Nat.card C : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff (Nat.card C) ℓ).mpr hℓ
  let e1 := (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology
    (ZMod ℓ) C (ZMod ℓ) n).toLinearEquiv
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := (two_mul m).symm
    rw [h2m] at e1 ⊢
    exact Module.Finite.equiv (e1.trans (cyclicCohomologyEvenEquiv (ZMod ℓ) g hg hcard m)).symm
  · exact Module.Finite.equiv (e1.trans (cyclicCohomologyOddEquiv (ZMod ℓ) g hg hcard m)).symm

/-- Odd-degree integral singular cohomology of `BC` vanishes for every finite cyclic group `C`. -/
theorem subsingleton_singularCohomology_cyclic_odd_int {C : Type} [CommGroup C] [Finite C]
    [IsCyclic C] (k : ℕ) :
    Subsingleton ((TopCat.of (classifyingSpace C)).singularCohomology mZ ℤ mZ (2 * k + 1)) := by
  have instFin : Fintype C := Fintype.ofFinite C
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  let e1 := (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ C ℤ (2 * k + 1)
    ).toLinearEquiv
  let e2 := Rep.FiniteCyclicGroup.groupCohomologyTrivialLinearEquivOdd ℤ ℤ g hg (2 * k + 1)
    ⟨k, rfl⟩
  have hne : (Nat.card C : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have instSub : Subsingleton (Submodule.torsionBy ℤ ℤ (Nat.card C)) := ⟨fun a b ↦ Subtype.ext <| by
    have ha : (Nat.card C : ℤ) * a.1 = 0 := by
      simpa only [Submodule.mem_torsionBy_iff, smul_eq_mul] using a.2
    have hb : (Nat.card C : ℤ) * b.1 = 0 := by
      simpa only [Submodule.mem_torsionBy_iff, smul_eq_mul] using b.2
    rw [(mul_eq_zero.mp ha).resolve_left hne, (mul_eq_zero.mp hb).resolve_left hne]⟩
  exact (e1.trans e2).injective.subsingleton

/-- Degree-`2` coordinate generator `pr_i^*(c₁(χ)_R) ∈ H²(B(Fin N → C); R)`. -/
@[expose] def torusSingT {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R] (N : ℕ)
    (i : Fin N) :
    (TopCat.of (classifyingSpace (Fin N → C))).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) 2 :=
  TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
    (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap) 2 (cyclicLineChernMod χ R)

/-- Explicit pullback formula for `torusSingT`. -/
theorem torusSingT_eq_pullback {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (N : ℕ) (i : Fin N) :
    torusSingT χ R N i =
      TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap) 2
        (cyclicLineChernMod χ R) := rfl

/-- Integral degree-`2` coordinate generator `pr_i^*(c₁(χ)) ∈ H²(B(Fin N → C); ℤ)`. -/
@[expose] def torusSingTInt {C : Type} [Group C] (χ : C →* Circle) (N : ℕ) (i : Fin N) :
    (TopCat.of (classifyingSpace (Fin N → C))).singularCohomology mZ ℤ mZ 2 :=
  TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap) 2 (cyclicLineChern χ)

/-- Explicit pullback formula for `torusSingTInt`. -/
theorem torusSingTInt_eq_pullback {C : Type} [Group C] (χ : C →* Circle) (N : ℕ) (i : Fin N) :
    torusSingTInt χ N i =
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap) 2
        (cyclicLineChern χ) := rfl

/-- Reduction of `torusSingTInt` to coefficients in `R` equals `torusSingT`. -/
theorem singularCohomologyIntToRing_torusSingTInt {C : Type} [Group C] (χ : C →* Circle)
    (R : Type) [CommRing R] (N : ℕ) (i : Fin N) :
    singularCohomologyIntToRing (TopCat.of (classifyingSpace (Fin N → C))) R 2
        (torusSingTInt χ N i) =
      torusSingT χ R N i := by
  change singularCohomologyIntToRing _ R 2 (TopCat.singularCohomologyMap _ 2 (cyclicLineChern χ)) =
    TopCat.singularCohomologyMap _ 2 (cyclicLineChernMod χ R)
  rw [cyclicLineChernMod_eq]
  exact singularCohomologyIntToRing_naturality _ R 2 (cyclicLineChern χ)

/-- Even-ring degree-`2` coordinate generator `t_i ∈ H^{2*}(B(Fin N → C); R)`. -/
@[expose] def torusSingEvenT {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (N : ℕ) (i : Fin N) :
    (TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyRing R :=
  DirectSum.of ((TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyGrade R) 1
    (torusSingT χ R N i)

/-- Explicit `DirectSum.of` formula for `torusSingEvenT`. -/
theorem torusSingEvenT_eq_of {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R]
    (N : ℕ) (i : Fin N) :
    torusSingEvenT χ R N i =
      DirectSum.of ((TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyGrade R) 1
        (torusSingT χ R N i) := rfl

end CyclicAndTorusGenerators

/-! ### Section 2: Brauer Circle Character and Diagonal Unitary Torus Chern Formula -/

section DiagonalTorusChern

/-- Faithful circle-valued Brauer character `Fqˣ ↪ Circle` attached to `brauerLiftHom Fq`. -/
@[expose] def brauerCircleChar (Fq : Type*) [Field Fq] [Finite Fq] : Fqˣ →* Circle where
  toFun u :=
    ⟨(brauerLiftHom Fq (Units.map (algebraMap Fq (AlgebraicClosure Fq)).toMonoidHom u) : ℂ),
      mem_sphere_zero_iff_norm.mpr (norm_brauerLiftHom Fq _)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp only [map_mul, Units.val_mul]; rfl)

/-- `brauerCircleChar Fq` is injective. -/
theorem injective_brauerCircleChar (Fq : Type*) [Field Fq] [Finite Fq] :
    Function.Injective (brauerCircleChar Fq) := by
  intro a b hab
  have hval :
      (brauerLiftHom Fq (Units.map (algebraMap Fq (AlgebraicClosure Fq)).toMonoidHom a) : ℂ) =
      (brauerLiftHom Fq (Units.map (algebraMap Fq (AlgebraicClosure Fq)).toMonoidHom b) : ℂ) :=
    congrArg Subtype.val hab
  have hu := brauerLiftHom_injective Fq (Units.ext hval)
  exact Units.ext ((algebraMap Fq (AlgebraicClosure Fq)).injective (congrArg Units.val hu))

/-- Diagonal unitary representation `(Fin N → C) →* U(N)` attached to `χ : C →* Circle`. -/
@[expose] def unitaryDiagTorus {C : Type*} [Group C] (χ : C →* Circle) (N : ℕ) :
    (Fin N → C) →* Matrix.unitaryGroup (Fin N) ℂ where
  toFun u := ⟨Matrix.diagonal fun i ↦ (χ (u i) : ℂ), by
    rw [Matrix.diagonal_mem_unitary]
    refine Pi.mem_unitary_iff.mpr fun i ↦ ?_
    rw [Unitary.mem_iff, Complex.star_def, Complex.conj_mul', Complex.mul_conj', Circle.norm_coe]
    simp⟩
  map_one' := Subtype.ext <| by ext i j; by_cases hij : i = j <;> simp [hij]
  map_mul' u v := Subtype.ext <| by simp [Matrix.diagonal_mul_diagonal]

/-- Identification of `unitaryDiagTorus (brauerCircleChar Fq) N` with `unitaryDiagTorusLift`. -/
theorem unitaryDiagTorus_brauerCircleChar (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ) :
    unitaryDiagTorus (brauerCircleChar Fq) N = unitaryDiagTorusLift Fq N := by
  ext u i j
  simp only [unitaryDiagTorus, unitaryDiagTorusLift_apply, brauerCircleChar, MonoidHom.coe_mk,
    OneHom.coe_mk]
  rfl

private def initTorusHom (C : Type*) [Group C] (N : ℕ) :
    (Fin (N + 1) → C) →* (Fin N → C) where
  toFun u i := u i.castSucc
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem unitaryDiagTorus_succ {C : Type*} [Group C] (χ : C →* Circle) (N : ℕ) :
    unitaryDiagTorus χ (N + 1) =
      unitaryDirectSum ((unitaryDiagTorus χ N).comp (initTorusHom C N))
        ((circleOneDim χ).comp (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N))) := by
  apply MonoidHom.ext; intro u; apply Subtype.ext; ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · have hlast : Fin.last N = Fin.natAdd N (0 : Fin 1) := by ext; simp
    rw [hlast, unitaryDirectSum_natAdd_natAdd]
    simp [unitaryDiagTorus, circleOneDim]
  · have hlast : Fin.last N = Fin.natAdd N (0 : Fin 1) := by ext; simp
    have hcast : j'.castSucc = Fin.castAdd 1 j' := rfl
    rw [hlast, hcast, unitaryDirectSum_natAdd_castAdd]
    have hne : Fin.natAdd N (0 : Fin 1) ≠ Fin.castAdd 1 j' := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [unitaryDiagTorus, hne]
  · have hlast : Fin.last N = Fin.natAdd N (0 : Fin 1) := by ext; simp
    have hcast : i'.castSucc = Fin.castAdd 1 i' := rfl
    rw [hlast, hcast, unitaryDirectSum_castAdd_natAdd]
    have hne : Fin.castAdd 1 i' ≠ Fin.natAdd N (0 : Fin 1) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [unitaryDiagTorus, hne]
  · have hci : i'.castSucc = Fin.castAdd 1 i' := rfl
    have hcj : j'.castSucc = Fin.castAdd 1 j' := rfl
    rw [hci, hcj, unitaryDirectSum_castAdd_castAdd]
    by_cases hij : i' = j'
    · subst hij; simp [unitaryDiagTorus, initTorusHom]; rfl
    · have hne : Fin.castAdd 1 i' ≠ Fin.castAdd 1 j' := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp [unitaryDiagTorus, initTorusHom, hij, hne]

private theorem totalChernClass_eq_of_grassmannHomotopic {B : Type} [TopologicalSpace B]
    {r₁ N₁ r₂ N₂ : ℕ} (h1 : r₁ ≤ N₁) (h2 : r₂ ≤ N₂)
    {f : C(B, finiteGrassmannian ℂ r₁ N₁)} {g : C(B, finiteGrassmannian ℂ r₂ N₂)}
    (h : GrassmannHomotopic f g) :
    totalChernClass f = totalChernClass g := by
  have hH := homotopic_grassmannToComplexBU_of_grassmannHomotopic h1 h2 h
  ext k
  rw [totalChernClass_apply, totalChernClass_apply,
    ← singularCohomologyMap_comp_grassmannToComplexBU_buChernClass h1 f k,
    ← singularCohomologyMap_comp_grassmannToComplexBU_buChernClass h2 g k]
  exact ConcreteCategory.congr_hom
    (TopCat.Homotopy.congr_singularCohomologyMap
      (f := TopCat.ofHom ((grassmannToComplexBU h1).comp f))
      (g := TopCat.ofHom ((grassmannToComplexBU h2).comp g)) hH.some mZ ℤ mZ (2 * k))
    (buChernClass k)

private theorem totalChernClass_rankOne {B : Type} [TopologicalSpace B] {N : ℕ}
    (f : C(B, finiteGrassmannian ℂ 1 N)) :
    totalChernClass f = 1 + evenHomog 1 (firstChernLine f) := by
  ext k
  rw [totalChernClass_apply, DirectSum.add_apply, TopCat.evenSingularCohomologyRing_one]
  cases k with
  | zero =>
    rw [chernClass_zero, DirectSum.of_eq_same, evenHomog_apply_of_ne (by omega), add_zero]
  | succ k =>
    cases k with
    | zero =>
      change chernClass f 1 =
        (DirectSum.of ((TopCat.of B).EvenSingularCohomologyGrade ℤ) 0
          ((TopCat.of B).singularCohomologyOne ℤ)) 1 + evenHomog 1 (firstChernLine f) 1
      rw [chernClass_one_eq_firstChernLine, DirectSum.of_eq_of_ne 0 1 _ (by omega), zero_add,
        evenHomog_apply_same]
    | succ k =>
      rw [chernClass_of_gt f (by omega), DirectSum.of_eq_of_ne 0 (k + 2) _ (by omega),
        evenHomog_apply_of_ne (by omega), add_zero]

private theorem totalChernClass_unitaryStageGrassmann_diag {C : Type} [Group C] (χ : C →* Circle)
    {M : ℕ} (hM : 1 ≤ M) :
    ∀ N : ℕ,
      totalChernClass (unitaryStageGrassmann (unitaryDiagTorus χ N) hM) =
        TopCat.evenSingularCohomologyRingMap ℤ
          (TopCat.ofHom (classifyingStageIncl (Fin N → C) M))
          (∏ i : Fin N, (1 + evenHomog 1 (torusSingTInt χ N i)))
  | 0 => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, map_one]
    have hconst : unitaryStageGrassmann (unitaryDiagTorus χ 0) hM =
        ContinuousMap.const _ (default : finiteGrassmannian ℂ 0 (M * 0)) :=
      ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [hconst, totalChernClass_const]
  | N + 1 => by
    have hEq := unitaryDiagTorus_succ χ N
    have hGH : GrassmannHomotopic (unitaryStageGrassmann (unitaryDiagTorus χ (N + 1)) hM)
        ⟨fun b ↦ finiteGrassmannian.blockSum
            (unitaryStageGrassmann ((unitaryDiagTorus χ N).comp (initTorusHom C N)) hM b)
            (unitaryStageGrassmann
              ((circleOneDim χ).comp (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N))) hM b),
          (continuous_blockSum (𝕜 := ℂ)).comp
            ((unitaryStageGrassmann _ hM).continuous.prodMk
              (unitaryStageGrassmann _ hM).continuous)⟩ := by
      rw [hEq]; exact (grassmannHomotopic_unitaryDirectSum _ _ hM).symm
    have h1 : totalChernClass (unitaryStageGrassmann (unitaryDiagTorus χ (N + 1)) hM) =
        totalChernClass (unitaryStageGrassmann ((unitaryDiagTorus χ N).comp (initTorusHom C N))
          hM) *
        totalChernClass (unitaryStageGrassmann
          ((circleOneDim χ).comp (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N))) hM) :=
      (totalChernClass_eq_of_grassmannHomotopic (Nat.le_mul_of_pos_left (N + 1) hM)
        (by have := Nat.le_mul_of_pos_left N hM; have := Nat.le_mul_of_pos_left 1 hM; omega)
        hGH).trans (totalChernClass_blockSum _ _)
    rw [h1, ← unitaryStageGrassmann_comp_map, ← unitaryStageGrassmann_comp_map,
      totalChernClass_comp, totalChernClass_comp,
      totalChernClass_unitaryStageGrassmann_diag χ hM N, totalChernClass_rankOne,
      ← classifyingStageIncl_cyclicLineChern χ hM]
    have hsq1 : TopCat.ofHom (classifyingStageMap (initTorusHom C N) M) ≫
        TopCat.ofHom (classifyingStageIncl (Fin N → C) M) =
      TopCat.ofHom (classifyingStageIncl (Fin (N + 1) → C) M) ≫
        TopCat.ofHom (initTorusHom C N).classifyingSpaceMap :=
      TopCat.ext fun b ↦ congrFun (congrArg DFunLike.coe
        (classifyingStageIncl_comp_map (initTorusHom C N) M)) b
    have hsq2 : TopCat.ofHom (classifyingStageMap (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N)) M) ≫
        TopCat.ofHom (classifyingStageIncl C M) =
      TopCat.ofHom (classifyingStageIncl (Fin (N + 1) → C) M) ≫
        TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N)).classifyingSpaceMap :=
      TopCat.ext fun b ↦ congrFun (congrArg DFunLike.coe
        (classifyingStageIncl_comp_map (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N)) M)) b
    rw [← AlgHom.comp_apply, ← TopCat.evenSingularCohomologyRingMap_comp, hsq1,
      TopCat.evenSingularCohomologyRingMap_comp, AlgHom.comp_apply]
    have hlast : TopCat.evenSingularCohomologyRingMap ℤ
        (TopCat.ofHom (classifyingStageMap (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N)) M))
        (1 + evenHomog 1 (TopCat.singularCohomologyMap (TopCat.ofHom (classifyingStageIncl C M))
          2 (cyclicLineChern χ))) =
      TopCat.evenSingularCohomologyRingMap ℤ
        (TopCat.ofHom (classifyingStageIncl (Fin (N + 1) → C) M))
        (1 + evenHomog 1 (torusSingTInt χ (N + 1) (Fin.last N))) := by
      simp only [map_add, map_one, evenSingularCohomologyRingMap_evenHomog]
      congr 2
      rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp, torusSingTInt_eq_pullback,
        ← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp, hsq2]
    rw [hlast, ← map_mul, Fin.prod_univ_castSucc]
    congr 1; rw [map_prod]; congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [map_add, map_one, evenSingularCohomologyRingMap_evenHomog]
    congr 2
    rw [torusSingTInt_eq_pullback, torusSingTInt_eq_pullback, ← ModuleCat.comp_apply,
      ← TopCat.singularCohomologyMap_comp]
    have hcoord : TopCat.ofHom (initTorusHom C N).classifyingSpaceMap ≫
        TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap =
      TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ C) i.castSucc).classifyingSpaceMap := by
      apply TopCat.ext; intro x
      change (Pi.evalMonoidHom (fun _ ↦ C) i).classifyingSpaceMap
        ((initTorusHom C N).classifyingSpaceMap x) = _
      rw [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp]; rfl
    rw [hcoord]

/-- Exact integral torus Chern class formula: pulling back `buChernClass k` along
`classifyingMapOfUnitary (unitaryDiagTorus χ N)` yields the degree-`k` component of
`∏ i : Fin N, (1 + evenHomog 1 (torusSingTInt χ N i))`. -/
theorem singularCohomologyMap_unitaryDiagTorus_buChernClass {C : Type} [Group C] (χ : C →* Circle)
    (N k : ℕ) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingMapOfUnitary (unitaryDiagTorus χ N))) (2 * k) (buChernClass k) =
      (∏ i : Fin N, (1 + evenHomog 1 (torusSingTInt χ N i))) k := by
  let M : ℕ := 2 * k + 2
  have hM : 1 ≤ M := by omega
  have hInj := (bijective_singularCohomologyMap_classifyingStageIncl (Fin N → C) ℤ ℤ
    (M := M) (q := 2 * k) (by omega)).1
  apply hInj
  have hL : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
      (TopCat.ofHom (classifyingStageIncl (Fin N → C) M)) (2 * k)
      (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingMapOfUnitary (unitaryDiagTorus χ N))) (2 * k) (buChernClass k)) =
      chernClass (unitaryStageGrassmann (unitaryDiagTorus χ N) hM) k := by
    change TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (classifyingStageIncl (Fin N → C) M)) (2 * k)
      (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingMapOfUnitary (unitaryDiagTorus χ N))) (2 * k) (buChernClass k)) =
      _
    rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp]
    have hfac : TopCat.ofHom (classifyingStageIncl (Fin N → C) M) ≫
        TopCat.ofHom (classifyingMapOfUnitary (unitaryDiagTorus χ N)) =
        TopCat.ofHom ((grassmannToComplexBU (Nat.le_mul_of_pos_left N hM)).comp
          (unitaryStageGrassmann (unitaryDiagTorus χ N) hM)) :=
      TopCat.ext fun b ↦ (congrFun (congrArg DFunLike.coe
        (grassmannToComplexBU_comp_unitaryStageGrassmann (unitaryDiagTorus χ N) hM)) b).symm
    rw [hfac, singularCohomologyMap_comp_grassmannToComplexBU_buChernClass]
  rw [hL, ← totalChernClass_apply, totalChernClass_unitaryStageGrassmann_diag χ hM N]
  have hApply : ∀ (x : (TopCat.of (classifyingSpace (Fin N → C))).EvenSingularCohomologyRing ℤ),
      TopCat.evenSingularCohomologyRingMap ℤ
          (TopCat.ofHom (classifyingStageIncl (Fin N → C) M)) x k =
        TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TopCat.ofHom (classifyingStageIncl (Fin N → C) M)) (2 * k) (x k) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of m a =>
      rw [TopCat.evenSingularCohomologyRingMap_of]
      by_cases hmk : m = k
      · subst hmk; simp
      · rw [DirectSum.of_eq_of_ne m k _ (Ne.symm hmk), DirectSum.of_eq_of_ne m k _ (Ne.symm hmk),
          map_zero]
    | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]
  exact hApply _

/-- Exact ring-coefficient torus Chern formula: reducing the pullback of `buChernClass k`
along `classifyingMapOfUnitary (unitaryDiagTorus χ N)` to any commutative ring `R` yields the
degree-`k` component of `∏ i : Fin N, (1 + torusSingEvenT χ R N i)`. -/
theorem singularCohomologyIntToRing_unitaryDiagTorus_buChernClass {C : Type} [Group C]
    (χ : C →* Circle) (R : Type) [CommRing R] (N k : ℕ) :
    singularCohomologyIntToRing (TopCat.of (classifyingSpace (Fin N → C))) R (2 * k)
        (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (TopCat.ofHom (classifyingMapOfUnitary (unitaryDiagTorus χ N))) (2 * k)
          (buChernClass k)) =
      (∏ i : Fin N, (1 + torusSingEvenT χ R N i)) k := by
  rw [singularCohomologyMap_unitaryDiagTorus_buChernClass,
    ← evenSingularCohomologyRingIntToRing_apply]
  have hprod : evenSingularCohomologyRingIntToRing (TopCat.of (classifyingSpace (Fin N → C))) R
      (∏ i : Fin N, (1 + evenHomog 1 (torusSingTInt χ N i))) =
      ∏ i : Fin N, (1 + torusSingEvenT χ R N i) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_add, map_one]
    change 1 + evenSingularCohomologyRingIntToRing _ R (DirectSum.of _ 1 _) = _
    rw [evenSingularCohomologyRingIntToRing_of, singularCohomologyIntToRing_torusSingTInt]
    rfl
  exact congrArg (fun w ↦ w k) hprod

end DiagonalTorusChern

/-! ### Section 3: Finite Field Extensions and Odd Integral Cohomology Killing on Tori -/

section TorusOddCohomologyKill

/-- Torus homomorphism `(Fin N → Kˣ) →* (Fin N → Lˣ)` induced by `ι : K →+* L`. -/
@[expose] def torusMapOfRingHom {K L : Type*} [Field K] [Field L] (ι : K →+* L) (N : ℕ) :
    (Fin N → Kˣ) →* (Fin N → Lˣ) where
  toFun u i := Units.map ι.toMonoidHom (u i)
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

/-- Coordinate evaluation of `torusMapOfRingHom`. -/
@[simp] theorem torusMapOfRingHom_apply {K L : Type*} [Field K] [Field L] (ι : K →+* L) (N : ℕ)
    (u : Fin N → Kˣ) (i : Fin N) :
    torusMapOfRingHom ι N u i = Units.map ι.toMonoidHom (u i) := rfl

/-- Functoriality of `torusMapOfRingHom` under ring homomorphism composition. -/
theorem torusMapOfRingHom_comp {K L E : Type*} [Field K] [Field L] [Field E]
    (ι₁ : K →+* L) (ι₂ : L →+* E) (N : ℕ) :
    torusMapOfRingHom (ι₂.comp ι₁) N =
      (torusMapOfRingHom ι₂ N).comp (torusMapOfRingHom ι₁ N) := by
  ext u i; rfl

/-- Existence of a finite field extension `ι : K →+* L` with `|L| = |K| ^ d` for any `d ≥ 1`. -/
theorem exists_finiteField_ext_card_pow (K : Type) [Field K] [Finite K] {d : ℕ} (hd : 1 ≤ d) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : K →+* L),
      Nat.card L = (Nat.card K) ^ d := by
  let p := ringChar K
  have hp : p.Prime := CharP.char_is_prime K p
  have instP : Fact p.Prime := ⟨hp⟩
  let instAlg : Algebra (ZMod p) K := ZMod.algebra K p
  have instFinK : Module.Finite (ZMod p) K := Module.Finite.of_finite
  let a := Module.finrank (ZMod p) K
  have ha : 1 ≤ a := Nat.succ_le_of_lt (Module.finrank_pos (R := ZMod p) (M := K))
  have had : a * d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  let L := GaloisField p (a * d)
  have hfinL : Module.finrank (ZMod p) L = a * d := GaloisField.finrank p had
  have hcardK : p ^ a = Nat.card K := FiniteField.pow_finrank_eq_natCard p K
  have hcardL : p ^ (a * d) = Nat.card L := by
    rw [← hfinL]; exact FiniteField.pow_finrank_eq_natCard p L
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := K) (L := L)
    (by rw [hfinL]; exact dvd_mul_right a d)
  refine ⟨L, inferInstance, inferInstance, f.toRingHom, ?_⟩
  rw [← hcardL, ← hcardK, pow_mul]

private theorem card_units_sq_dvd_of_card_pow (K L : Type) [Field K] [Finite K] [Field L]
    [Finite L] (hcard : Nat.card L = (Nat.card K) ^ (Nat.card K - 1)) :
    (Nat.card Kˣ) * (Nat.card Kˣ) ∣ Nat.card Lˣ := by
  classical
  have instFK : Fintype K := Fintype.ofFinite K
  have instFL : Fintype L := Fintype.ofFinite L
  have hK : Nat.card Kˣ = Nat.card K - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have hL : Nat.card Lˣ = Nat.card L - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have hQ0 : 2 ≤ Nat.card K := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  set Q := Nat.card K
  have hQ : 2 ≤ Q := hQ0
  set m := Q - 1
  have hm : 1 ≤ m := by omega
  rw [hK, hL, hcard]
  have hgeom : Q ^ m - 1 = m * ∑ i ∈ Finset.range m, Q ^ i := by
    have h1 := geom_sum_mul (Q : ℤ) m
    have h2 : ((Q ^ m - 1 : ℕ) : ℤ) = ((Q : ℤ) - 1) * ∑ i ∈ Finset.range m, (Q : ℤ) ^ i := by
      have hle : 1 ≤ Q ^ m := Nat.one_le_pow m Q (by omega)
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, mul_comm, h1]
    have h3 : ((m * ∑ i ∈ Finset.range m, Q ^ i : ℕ) : ℤ) =
        ((Q : ℤ) - 1) * ∑ i ∈ Finset.range m, (Q : ℤ) ^ i := by
      rw [Nat.cast_mul, Nat.cast_sum, show (m : ℤ) = (Q : ℤ) - 1 by omega]
      simp only [Nat.cast_pow]
    exact Int.ofNat.inj (h2.trans h3.symm)
  rw [hgeom]
  refine mul_dvd_mul_left m ?_
  rw [← ZMod.natCast_eq_zero_iff]
  have hQm : (Q : ZMod m) = 1 := by
    have hEq : Q = m + 1 := by omega
    rw [hEq, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  rw [Nat.cast_sum]
  simp only [Nat.cast_pow, hQm, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, ZMod.natCast_self]

private theorem ses_comp_mid_eq_zero {S₁ S₂ S₃ : ShortComplex (ModuleCat.{0} ℤ)}
    (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (ψ : S₂ ⟶ S₃) (hφ₃ : φ.τ₃ = 0) (hψ₁ : ψ.τ₁ = 0) :
    φ.τ₂ ≫ ψ.τ₂ = 0 := by
  ext x
  have hgx : S₂.g (φ.τ₂ x) = 0 := by
    have h1 : (φ.τ₂ ≫ S₂.g) x = (S₁.g ≫ φ.τ₃) x := congrArg (fun k : S₁.X₂ ⟶ S₂.X₃ ↦ k x) φ.comm₂₃
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hφ₃] at h1
    exact h1
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff S₂).mp hS₂.exact (φ.τ₂ x) hgx
  have h2 : (S₂.f ≫ ψ.τ₂) a = (ψ.τ₁ ≫ S₃.f) a :=
    congrArg (fun k : S₂.X₁ ⟶ S₃.X₂ ↦ k a) ψ.comm₁₂.symm
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hψ₁] at h2
  change ψ.τ₂ (φ.τ₂ x) = 0
  rw [← ha, h2]; simp

private theorem exists_nsmul_eq_of_nsmul_eq_zero_zmod {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (z : ZMod (m * n)) (hz : n • z = 0) :
    ∃ w : ZMod (m * n), m • w = z := by
  have instNZ : NeZero (m * n) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have h0 : ((n * z.val : ℕ) : ZMod (m * n)) = 0 := by
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul] using hz
  have hdvd : n * m ∣ n * z.val := mul_comm m n ▸ (ZMod.natCast_eq_zero_iff _ _).mp h0
  obtain ⟨q, hq⟩ := (mul_dvd_mul_iff_left (by omega : n ≠ 0)).mp hdvd
  refine ⟨(q : ZMod (m * n)), ?_⟩
  rw [nsmul_eq_mul, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]

private theorem card_units_nsmul_torus_singularHomology_eq_zero (K : Type) [Field K] [Finite K]
    (N n : ℕ)
    (x : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj mZ).obj
      (TopCat.of (classifyingSpace (Fin N → Kˣ))))) :
    (Nat.card Kˣ) • x = 0 := by
  have instFU : Fintype Kˣ := Fintype.ofFinite Kˣ
  have hexp : Monoid.exponent (Fin N → Kˣ) ∣ Nat.card Kˣ := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun u ↦ funext fun i ↦ ?_
    rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
  obtain ⟨t, ht⟩ := hexp
  have h0 : Monoid.exponent (Fin N → Kˣ) • x = 0 :=
    TauCeti.exponent_nsmul_classifyingSpace_singularHomology_eq_zero (k := ℤ)
      (G := Fin N → Kˣ) (n := n) x
  have hcomm : Monoid.exponent (Fin N → Kˣ) * t = t * Monoid.exponent (Fin N → Kˣ) := mul_comm _ _
  calc (Nat.card Kˣ) • x
      = t • (Monoid.exponent (Fin N → Kˣ) • x) := by rw [ht, hcomm, mul_nsmul']
    _ = 0 := (congrArg (t • ·) h0).trans (smul_zero t)

private theorem exists_card_units_nsmul_eq_map_cyclic (K L : Type) [Field K] [Finite K]
    [Field L] [Finite L] (ι : K →+* L)
    (hdvd : Nat.card Kˣ * Nat.card Kˣ ∣ Nat.card Lˣ) (q : ℕ) (hq : Odd q)
    (y : (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).obj
      (TopCat.of (classifyingSpace Kˣ)))) :
    ∃ w : (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).obj
        (TopCat.of (classifyingSpace Lˣ))),
      (Nat.card Kˣ) • w =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).map
          (TopCat.ofHom (Units.map ι.toMonoidHom).classifyingSpaceMap)) y := by
  have instFK : Fintype Kˣ := Fintype.ofFinite Kˣ
  have instFL : Fintype Lˣ := Fintype.ofFinite Lˣ
  obtain ⟨gL, hgL⟩ := IsCyclic.exists_generator (α := Lˣ)
  let eL : (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).obj
      (TopCat.of (classifyingSpace Lˣ))) ≃ₗ[ℤ] ZMod (Nat.card Lˣ) :=
    TauCeti.classifyingSpaceSingularHomologyIntLinearEquivOdd gL hgL q hq
  obtain ⟨k, hk⟩ := hdvd
  have hKpos : 1 ≤ Nat.card Kˣ := Nat.card_pos
  have hkpos : 1 ≤ k := by
    have hLpos : 1 ≤ Nat.card Lˣ := Nat.card_pos
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · rw [mul_zero] at hk; omega
    · exact hp
  have hcardL : Nat.card Lˣ = (Nat.card Kˣ * k) * Nat.card Kˣ := by rw [hk]; ring
  let z0 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).obj
      (TopCat.of (classifyingSpace Lˣ))) :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).map
      (TopCat.ofHom (Units.map ι.toMonoidHom).classifyingSpaceMap)) y
  have hy0 : (Nat.card Kˣ) • y = 0 := by
    obtain ⟨m, rfl⟩ := hq
    have hexp : Monoid.exponent Kˣ ∣ Nat.card Kˣ :=
      Monoid.exponent_dvd_of_forall_pow_eq_one fun u ↦ by
        rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    obtain ⟨t, ht⟩ := hexp
    have h0 : Monoid.exponent Kˣ • y = 0 :=
      TauCeti.exponent_nsmul_classifyingSpace_singularHomology_eq_zero (k := ℤ)
        (G := Kˣ) (n := 2 * m) y
    have hcomm : Monoid.exponent Kˣ * t = t * Monoid.exponent Kˣ := mul_comm _ _
    calc (Nat.card Kˣ) • y
        = t • (Monoid.exponent Kˣ • y) := by rw [ht, hcomm, mul_nsmul']
      _ = 0 := (congrArg (t • ·) h0).trans (smul_zero t)
  have hz0 : (Nat.card Kˣ) • z0 = 0 := by
    change (Nat.card Kˣ) • (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).map
      (TopCat.ofHom (Units.map ι.toMonoidHom).classifyingSpaceMap)) y = 0
    rw [← map_nsmul, hy0, map_zero]
  let eCast : ZMod (Nat.card Lˣ) ≃ₗ[ℤ] ZMod ((Nat.card Kˣ * k) * Nat.card Kˣ) :=
    (ZMod.ringEquivCongr hcardL).toAddEquiv.toIntLinearEquiv
  have hze : (Nat.card Kˣ) • (eCast (eL z0)) = 0 := by
    rw [← map_nsmul eCast, ← map_nsmul eL, hz0, map_zero, map_zero]
  obtain ⟨w0, hw0⟩ := exists_nsmul_eq_of_nsmul_eq_zero_zmod
    (Nat.mul_pos hKpos hkpos) hKpos (eCast (eL z0)) hze
  refine ⟨k • eL.symm (eCast.symm w0), ?_⟩
  apply eL.injective; apply eCast.injective
  rw [map_nsmul eL, map_nsmul eL, map_nsmul eCast, map_nsmul eCast,
    eL.apply_symm_apply, eCast.apply_symm_apply, ← mul_nsmul, mul_comm k (Nat.card Kˣ), hw0]

private theorem isZero_tor_one_homology_zero_right (M : ModuleCat.{0} ℤ) (Y : TopCat.{0}) :
    IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj M).obj
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj mZ).obj Y)) := by
  let H₀ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj mZ).obj Y
  have instPr : Projective H₀ := Projective.of_iso (Y.singularHomology₀Iso mZ).symm inferInstance
  exact isZero_Tor_succ_of_projective (ModuleCat.{0} ℤ) M H₀ 0

private theorem isZero_tor_one_homology_zero_left (X : TopCat.{0}) (N : ModuleCat.{0} ℤ) :
    IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj mZ).obj X)).obj N) := by
  let H₀ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj mZ).obj X
  have hProj : Projective H₀ := Projective.of_iso (X.singularHomology₀Iso mZ).symm inferInstance
  have instMP : Module.Projective ℤ H₀ := (IsProjective.iff_projective H₀).2 hProj
  have instPH : ((tensoringLeft (ModuleCat.{0} ℤ)).obj H₀).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun S hS ↦
      Module.Flat.lTensor_shortComplex_exact H₀ S hS
  exact Functor.isZero_leftDerived_succ _ _ 0

private theorem isZero_tor_one_punit_left (N : ModuleCat.{0} ℤ) :
    IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of.{0} ℤ PUnit.{1})).obj N) := by
  have instMP : Module.Projective ℤ (ModuleCat.of.{0} ℤ PUnit.{1}) := Module.Projective.of_free
  have instPH : ((tensoringLeft (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of.{0} ℤ PUnit.{1})).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun S hS ↦
      Module.Flat.lTensor_shortComplex_exact (ModuleCat.of.{0} ℤ PUnit.{1}) S hS
  exact Functor.isZero_leftDerived_succ _ _ 0

private theorem tor_one_map_zero_app {X Y : ModuleCat.{0} ℤ} (N : ModuleCat.{0} ℤ) :
    ((Tor (ModuleCat.{0} ℤ) 1).map (0 : X ⟶ Y)).app N = 0 := by
  have h0 : (0 : X ⟶ Y) =
      (0 : X ⟶ ModuleCat.of.{0} ℤ PUnit.{1}) ≫ (0 : ModuleCat.of.{0} ℤ PUnit.{1} ⟶ Y) := by simp
  rw [h0, Functor.map_comp, NatTrans.comp_app]
  have hZ : ((Tor (ModuleCat.{0} ℤ) 1).map (0 : X ⟶ ModuleCat.of.{0} ℤ PUnit.{1})).app N = 0 :=
    (isZero_tor_one_punit_left N).eq_of_tgt _ 0
  rw [hZ, Limits.zero_comp]

private theorem kunneth_outer_zero_of_even_and_index (K L : Type) [Field K] [Finite K]
    [Field L] [Finite L] (ι : K →+* L) (N : ℕ)
    (hEven : ∀ m : ℕ, 1 ≤ m →
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
        (TopCat.ofHom (torusMapOfRingHom ι N).classifyingSpaceMap) = 0)
    (hdvd : Nat.card Kˣ * Nat.card Kˣ ∣ Nat.card Lˣ) (m : ℕ) (hm : 1 ≤ m) :
    let f : TopCat.of (classifyingSpace (Fin N → Kˣ)) ⟶
        TopCat.of (classifyingSpace (Fin N → Lˣ)) :=
      TopCat.ofHom (torusMapOfRingHom ι N).classifyingSpaceMap
    let g : TopCat.of (classifyingSpace Kˣ) ⟶ TopCat.of (classifyingSpace Lˣ) :=
      TopCat.ofHom (Units.map ι.toMonoidHom).classifyingSpaceMap
    let φ := TopCat.singularHomologyKunnethShortComplexMap f g mZ mZ (2 * m - 1)
    φ.τ₁ = 0 ∧ φ.τ₃ = 0 := by
  intro f g φ
  constructor
  · refine GradedObject.mapObj_ext _ _ _ _ fun ⟨p, q⟩ hpq ↦ ?_
    rw [TopCat.singularHomologyKunnethShortComplexMap_τ₁]
    change GradedObject.Monoidal.ιTensorObj _ _ p q (2 * m - 1 + 1) hpq ≫
        GradedObject.Monoidal.tensorHom _ _ (2 * m - 1 + 1) = _
    rw [GradedObject.Monoidal.ι_tensorHom]
    have hcomp : (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj mZ).map f ⊗ₘ
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).map g) = 0 := by
      rcases Nat.even_or_odd q with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hp : p = 2 * m := by dsimp at hpq; omega
          subst hp
          refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
          change (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map f x) ⊗ₜ[ℤ]
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) (0 + 0)).obj mZ).map g y) = 0
          rw [hEven m hm]; simp
        · have instNZ : NeZero (j + j) := ⟨by omega⟩
          have instSub : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + j)).obj
              mZ).obj (TopCat.of (classifyingSpace Kˣ))) :=
            TauCeti.subsingleton_classifyingSpace_singularHomology_int_of_even (G := Kˣ)
              (j + j) ⟨j, rfl⟩
          refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
          rw [Subsingleton.elim y 0]
          change (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj mZ).map f x) ⊗ₜ[ℤ]
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + j)).obj mZ).map g 0) = 0
          rw [map_zero, TensorProduct.tmul_zero]
      · have hp1 : 1 ≤ p := by dsimp at hpq; omega
        obtain ⟨p', rfl⟩ : ∃ p', p' + 1 = p := ⟨p - 1, by omega⟩
        refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
        obtain ⟨w, hw⟩ := exists_card_units_nsmul_eq_map_cyclic K L ι hdvd (2 * j + 1) ⟨j, rfl⟩ y
        change (((singularHomologyFunctor (ModuleCat.{0} ℤ) (p' + 1)).obj mZ).map f x) ⊗ₜ[ℤ]
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * j + 1)).obj mZ).map g y) = 0
        rw [← hw, ← TensorProduct.smul_tmul, ← map_nsmul,
          card_units_nsmul_torus_singularHomology_eq_zero K N p' x, map_zero,
          TensorProduct.zero_tmul]
    rw [hcomp, Limits.zero_comp]
    exact Limits.comp_zero.symm
  · refine GradedObject.mapObj_ext _ _ _ _ fun ⟨p, q⟩ hpq ↦ ?_
    rw [TopCat.singularHomologyKunnethShortComplexMap_τ₃]
    change GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{0} ℤ) 1) _ _ _ p q _ hpq ≫
        GradedObject.mapBifunctorMapMap (Tor (ModuleCat.{0} ℤ) 1) _ _ _ (2 * m - 1) = _
    rw [GradedObject.ι_mapBifunctorMapMap]
    have hcomp : (((Tor (ModuleCat.{0} ℤ) 1).map
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj mZ).map f)).app _ ≫
        ((Tor (ModuleCat.{0} ℤ) 1).obj _).map
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj mZ).map g)) = 0 := by
      rcases Nat.even_or_odd q with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact (isZero_tor_one_homology_zero_right _ _).eq_of_src _ _
        · have instNZ : NeZero (j + j) := ⟨by omega⟩
          have hSub : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + j)).obj
              mZ).obj (TopCat.of (classifyingSpace Kˣ))) :=
            TauCeti.subsingleton_classifyingSpace_singularHomology_int_of_even (G := Kˣ)
              (j + j) ⟨j, rfl⟩
          have hZero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + j)).obj
              mZ).obj (TopCat.of (classifyingSpace Kˣ))) :=
            ModuleCat.isZero_of_subsingleton _
          have instPr : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) (j + j)).obj
              mZ).obj (TopCat.of (classifyingSpace Kˣ))) :=
            Projective.of_iso hZero.isoZero.symm inferInstance
          exact (isZero_Tor_succ_of_projective (ModuleCat.{0} ℤ) _ _ 0).eq_of_src _ _
      · rcases Nat.eq_zero_or_pos p with rfl | hppos
        · exact (isZero_tor_one_homology_zero_left _ _).eq_of_src _ _
        · have hpeven : Even p := ⟨p / 2, by have : p + (2 * j + 1) = 2 * m - 1 := hpq; omega⟩
          obtain ⟨r, hr⟩ := hpeven
          have hp2r : p = 2 * r := by omega
          have hr1 : 1 ≤ r := by omega
          subst hp2r
          rw [hEven r hr1, tor_one_map_zero_app, Limits.zero_comp]
    rw [← Category.assoc, hcomp, Limits.zero_comp]
    exact Limits.comp_zero.symm

private def torusSnocEquiv (C : Type*) [Group C] (N : ℕ) :
    (Fin (N + 1) → C) ≃* (Fin N → C) × C where
  toFun u := (fun i ↦ u i.castSucc, u (Fin.last N))
  invFun p := Fin.snoc p.1 p.2
  left_inv u := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc]
  right_inv p := Prod.ext (funext fun i ↦ by simp [Fin.snoc]) (by simp [Fin.snoc])
  map_mul' _ _ := rfl

private theorem exists_finiteField_ext_torus_evenHomology_zero (K : Type) [Field K] [Finite K]
    (N : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (ι : K →+* L),
      ∀ m : ℕ, 1 ≤ m →
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
          (TopCat.ofHom (torusMapOfRingHom ι N).classifyingSpaceMap) = 0 := by
  induction N generalizing K with
  | zero =>
    refine ⟨K, inferInstance, inferInstance, RingHom.id K, fun m hm ↦ ?_⟩
    have instCyc : IsCyclic (Fin 0 → Kˣ) := ⟨⟨1, fun x ↦ ⟨0, Subsingleton.elim _ x⟩⟩⟩
    have instNZ : NeZero (2 * m) := ⟨by omega⟩
    have instSub : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).obj
        (TopCat.of (classifyingSpace (Fin 0 → Kˣ)))) :=
      TauCeti.subsingleton_classifyingSpace_singularHomology_int_of_even (G := Fin 0 → Kˣ)
        (2 * m) ⟨m, two_mul m⟩
    ext x
    rw [Subsingleton.elim x 0, map_zero]; rfl
  | succ N ih =>
    have hHalfStep : ∀ (F : Type) [Field F] [Finite F],
        ∃ (F₂ : Type) (_ : Field F₂) (_ : Finite F₂) (j : F →+* F₂),
          (∀ m : ℕ, 1 ≤ m →
            ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
              (TopCat.ofHom (torusMapOfRingHom j N).classifyingSpaceMap) = 0) ∧
          Nat.card Fˣ * Nat.card Fˣ ∣ Nat.card F₂ˣ := by
      intro F _ _
      obtain ⟨F₁, _, _, j₁, hj₁⟩ := ih F
      have instF1 : Fintype F₁ := Fintype.ofFinite F₁
      have hF1pos : 1 ≤ Nat.card F₁ - 1 := by
        rw [Nat.card_eq_fintype_card]; have := Fintype.one_lt_card (α := F₁); omega
      obtain ⟨F₂, _, _, j₂, hcard₂⟩ :=
        exists_finiteField_ext_card_pow F₁ (d := Nat.card F₁ - 1) hF1pos
      have hsq₁ : Nat.card F₁ˣ * Nat.card F₁ˣ ∣ Nat.card F₂ˣ :=
        card_units_sq_dvd_of_card_pow F₁ F₂ hcard₂
      have hFdvd : Nat.card Fˣ ∣ Nat.card F₁ˣ := by
        have hInj : Function.Injective (Units.map j₁.toMonoidHom) :=
          Units.map_injective j₁.injective
        let S : Subgroup F₁ˣ := (Units.map j₁.toMonoidHom).range
        let eS : Fˣ ≃ S := Equiv.ofBijective
          (fun a ↦ ⟨Units.map j₁.toMonoidHom a, ⟨a, rfl⟩⟩)
          ⟨fun a b h ↦ hInj (congrArg Subtype.val h),
            fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
        rw [Nat.card_congr eS]
        exact Subgroup.card_subgroup_dvd_card S
      refine ⟨F₂, inferInstance, inferInstance, j₂.comp j₁, fun m hm ↦ ?_,
        dvd_trans (mul_dvd_mul hFdvd hFdvd) hsq₁⟩
      rw [torusMapOfRingHom_comp, MonoidHom.classifyingSpaceMap_comp, TopCat.ofHom_comp,
        Functor.map_comp, hj₁ m hm, Limits.zero_comp]
    obtain ⟨F, _, _, ι₁, hEven₁, hdvd₁⟩ := hHalfStep K
    obtain ⟨L, _, _, ι₂, hEven₂, hdvd₂⟩ := hHalfStep F
    refine ⟨L, inferInstance, inferInstance, ι₂.comp ι₁, fun m hm ↦ ?_⟩
    let f₁ : TopCat.of (classifyingSpace (Fin N → Kˣ)) ⟶
        TopCat.of (classifyingSpace (Fin N → Fˣ)) :=
      TopCat.ofHom (torusMapOfRingHom ι₁ N).classifyingSpaceMap
    let g₁ : TopCat.of (classifyingSpace Kˣ) ⟶ TopCat.of (classifyingSpace Fˣ) :=
      TopCat.ofHom (Units.map ι₁.toMonoidHom).classifyingSpaceMap
    let f₂ : TopCat.of (classifyingSpace (Fin N → Fˣ)) ⟶
        TopCat.of (classifyingSpace (Fin N → Lˣ)) :=
      TopCat.ofHom (torusMapOfRingHom ι₂ N).classifyingSpaceMap
    let g₂ : TopCat.of (classifyingSpace Fˣ) ⟶ TopCat.of (classifyingSpace Lˣ) :=
      TopCat.ofHom (Units.map ι₂.toMonoidHom).classifyingSpaceMap
    have ⟨hφ₁, hφ₃⟩ := kunneth_outer_zero_of_even_and_index K F ι₁ N hEven₁ hdvd₁ m hm
    have ⟨hψ₁, hψ₃⟩ := kunneth_outer_zero_of_even_and_index F L ι₂ N hEven₂ hdvd₂ m hm
    let φ := TopCat.singularHomologyKunnethShortComplexMap f₁ g₁ mZ mZ (2 * m - 1)
    let ψ := TopCat.singularHomologyKunnethShortComplexMap f₂ g₂ mZ mZ (2 * m - 1)
    have hMid0 : φ.τ₂ ≫ ψ.τ₂ = 0 :=
      ses_comp_mid_eq_zero (TopCat.singularHomologyKunnethShortComplex_shortExact _ _ _ _ _)
        φ ψ hφ₃ hψ₁
    have hProdTensor0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj
          (mZ ⊗ mZ)).map ((f₁ ≫ f₂) ⊗ₘ (g₁ ≫ g₂)) = 0 := by
      have h2m : 2 * m - 1 + 1 = 2 * m := by omega
      have hMid0' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m - 1 + 1)).obj
          (mZ ⊗ mZ)).map ((f₁ ⊗ₘ g₁) ≫ (f₂ ⊗ₘ g₂)) = 0 := by
        rw [Functor.map_comp]
        simpa only [φ, ψ, TopCat.singularHomologyKunnethShortComplexMap_τ₂] using hMid0
      rw [← tensorHom_comp_tensorHom]
      exact h2m ▸ hMid0'
    have hProd0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
        ((f₁ ≫ f₂) ⊗ₘ (g₁ ≫ g₂)) = 0 := by
      let u : mZ ⊗ mZ ⟶ mZ := (λ_ mZ).hom
      have hNat := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).map u).naturality
        ((f₁ ≫ f₂) ⊗ₘ (g₁ ≫ g₂))
      rw [hProdTensor0, Limits.zero_comp] at hNat
      have instIsoU : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).map u).app
          (TopCat.of (classifyingSpace (Fin N → Kˣ)) ⊗ TopCat.of (classifyingSpace Kˣ))) :=
        inferInstance
      exact (cancel_epi (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).map u).app _)).mp
        (hNat.symm.trans Limits.comp_zero.symm)
    let prodMap (E : Type) [Field E] :
        TopCat.of (classifyingSpace ((Fin N → Eˣ) × Eˣ)) ⟶
          TopCat.of (classifyingSpace (Fin N → Eˣ)) ⊗ TopCat.of (classifyingSpace Eˣ) :=
      TopCat.ofHom (classifyingSpaceProdMap (Fin N → Eˣ) Eˣ)
    let compMap (E : Type) [Field E] :
        TopCat.of (classifyingSpace (Fin (N + 1) → Eˣ)) ⟶
          TopCat.of (classifyingSpace (Fin N → Eˣ)) ⊗ TopCat.of (classifyingSpace Eˣ) :=
      TopCat.ofHom (torusSnocEquiv Eˣ N).toMonoidHom.classifyingSpaceMap ≫ prodMap E
    have hProdFst (E : Type) [Field E] :
        prodMap E ≫ CartesianMonoidalCategory.fst _ _ =
          TopCat.ofHom (MonoidHom.fst (Fin N → Eˣ) Eˣ).classifyingSpaceMap := by
      ext x; exact congrArg Prod.fst (classifyingSpaceProdMap_apply (Fin N → Eˣ) Eˣ x)
    have hProdSnd (E : Type) [Field E] :
        prodMap E ≫ CartesianMonoidalCategory.snd _ _ =
          TopCat.ofHom (MonoidHom.snd (Fin N → Eˣ) Eˣ).classifyingSpaceMap := by
      ext x; exact congrArg Prod.snd (classifyingSpaceProdMap_apply (Fin N → Eˣ) Eˣ x)
    have hComm : TopCat.ofHom (torusMapOfRingHom (ι₂.comp ι₁) (N + 1)).classifyingSpaceMap ≫
          compMap L =
        compMap K ≫ ((f₁ ≫ f₂) ⊗ₘ (g₁ ≫ g₂)) := by
      apply CartesianMonoidalCategory.hom_ext
      · conv_rhs =>
          rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst]
          dsimp only [compMap]
          rw [Category.assoc, ← Category.assoc (prodMap K), hProdFst]
        simp only [compMap, Category.assoc, hProdFst, f₁, f₂, ← TopCat.ofHom_comp,
          ← MonoidHom.classifyingSpaceMap_comp]
        congr 2
      · conv_rhs =>
          rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd]
          dsimp only [compMap]
          rw [Category.assoc, ← Category.assoc (prodMap K), hProdSnd]
        simp only [compMap, Category.assoc, hProdSnd, g₁, g₂, ← TopCat.ofHom_comp,
          ← MonoidHom.classifyingSpaceMap_comp]
        congr 2
    have hIsoL : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
        (compMap L)) := by
      change IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
        (TopCat.ofHom (torusSnocEquiv Lˣ N).toMonoidHom.classifyingSpaceMap ≫ prodMap L))
      rw [Functor.map_comp]
      have instIsoS : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
            (TopCat.ofHom (torusSnocEquiv Lˣ N).toMonoidHom.classifyingSpaceMap)) := by
        refine ⟨⟨((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
            (TopCat.ofHom (torusSnocEquiv Lˣ N).symm.toMonoidHom.classifyingSpaceMap), ?_, ?_⟩⟩
        · rw [← Functor.map_comp, ← TopCat.ofHom_comp, ← MonoidHom.classifyingSpaceMap_comp,
            show (torusSnocEquiv Lˣ N).symm.toMonoidHom.comp (torusSnocEquiv Lˣ N).toMonoidHom =
              MonoidHom.id _ from MonoidHom.ext fun u ↦ (torusSnocEquiv Lˣ N).left_inv u,
            MonoidHom.classifyingSpaceMap_id]
          exact CategoryTheory.Functor.map_id _ _
        · rw [← Functor.map_comp, ← TopCat.ofHom_comp, ← MonoidHom.classifyingSpaceMap_comp,
            show (torusSnocEquiv Lˣ N).toMonoidHom.comp (torusSnocEquiv Lˣ N).symm.toMonoidHom =
              MonoidHom.id _ from MonoidHom.ext fun p ↦ (torusSnocEquiv Lˣ N).right_inv p,
            MonoidHom.classifyingSpaceMap_id]
          exact CategoryTheory.Functor.map_id _ _
      have instIsoP : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
          (prodMap L)) :=
        TauCeti.isIso_singularHomologyMap_classifyingSpaceProdMap (Fin N → Lˣ) Lˣ ℤ (2 * m)
      exact IsIso.comp_isIso
    have hMapEq := congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map) hComm
    conv_lhs at hMapEq => rw [CategoryTheory.Functor.map_comp]
    conv_rhs at hMapEq => rw [CategoryTheory.Functor.map_comp, hProd0, Limits.comp_zero]
    exact (cancel_mono (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map
      (compMap L))).mp (hMapEq.trans Limits.zero_comp.symm)

/-- Odd integral cohomology killing on diagonal tori: for every finite field `K` and torus rank
`N : ℕ`, there exists a finite field extension `ι : K →+* L` such that
`(B(torusMapOfRingHom ι N))^* = 0 : H^{2m+1}(BT_N(L); ℤ) → H^{2m+1}(BT_N(K); ℤ)` for all `m : ℕ`
(and on every finite Milnor stage `B_M(T_N(L)) → B_M(T_N(K))` in degrees `2m + 3 ≤ M`). -/
theorem exists_finiteField_ext_torus_oddCohomology_zero (K : Type) [Field K] [Finite K] (N : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (ι : K →+* L),
      (∀ m : ℕ,
        TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (TopCat.ofHom (torusMapOfRingHom ι N).classifyingSpaceMap) (2 * m + 1) = 0) ∧
      (∀ (M m : ℕ), 2 * m + 3 ≤ M →
        TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (TopCat.ofHom (classifyingStageMap (torusMapOfRingHom ι N) M)) (2 * m + 1) = 0) := by
  obtain ⟨L, _, _, ι, hEven⟩ := exists_finiteField_ext_torus_evenHomology_zero K N
  have hGlobal : ∀ m : ℕ,
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (torusMapOfRingHom ι N).classifyingSpaceMap) (2 * m + 1) = 0 := by
    intro m
    let f : TopCat.of (classifyingSpace (Fin N → Kˣ)) ⟶
        TopCat.of (classifyingSpace (Fin N → Lˣ)) :=
      TopCat.ofHom (torusMapOfRingHom ι N).classifyingSpaceMap
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have instPr : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj mZ).obj
          (TopCat.of (classifyingSpace (Fin N → Kˣ)))) :=
        Projective.of_iso ((TopCat.of (classifyingSpace (Fin N → Kˣ))).singularHomology₀Iso mZ).symm
          inferInstance
      have hBij := (TopCat.of (classifyingSpace (Fin N → Kˣ)))
        |>.singularKronecker_bijective_succ_of_projective_homology mZ mZ 0
      have hSubHom : Subsingleton ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj mZ).obj
          (TopCat.of (classifyingSpace (Fin N → Kˣ)))) ⟶ mZ) := ⟨fun g₁ g₂ ↦ by
        ext z
        have hz := card_units_nsmul_torus_singularHomology_eq_zero K N 0 z
        have hEq (g : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj mZ).obj
            (TopCat.of (classifyingSpace (Fin N → Kˣ)))) ⟶ mZ) : g z = 0 := by
          have h1 : (Nat.card Kˣ : ℤ) * (g z : ℤ) = 0 := by
            rw [← nsmul_eq_mul, ← map_nsmul, hz, map_zero]
          exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
        exact (hEq g₁).trans (hEq g₂).symm⟩
      have instSub : Subsingleton ((TopCat.of (classifyingSpace (Fin N → Kˣ))).singularCohomology
          mZ ℤ mZ 1) := hBij.1.subsingleton
      ext α
      exact Subsingleton.elim _ _
    · ext α
      have hKron0 : (TopCat.of (classifyingSpace (Fin N → Lˣ))).singularKronecker (R := mZ)
          (M := mZ) ℤ (2 * m + 1) α = 0 := by
        ext z
        have hz := card_units_nsmul_torus_singularHomology_eq_zero L N (2 * m) z
        have h1 : (Nat.card Lˣ : ℤ) *
            (((TopCat.of (classifyingSpace (Fin N → Lˣ))).singularKronecker (R := mZ)
              (M := mZ) ℤ (2 * m + 1) α) z : ℤ) = 0 := by
          rw [← nsmul_eq_mul, ← map_nsmul, hz, map_zero]
        exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      obtain ⟨e, he⟩ := ((TopCat.of (classifyingSpace (Fin N → Lˣ)))
        |>.exact_singularExtToCohomology_singularKronecker mZ mZ (2 * m) α).mp hKron0
      rw [← he, ← TopCat.singularExtToCohomology_naturality (R := mZ) (M := mZ) f (2 * m) e]
      have hf0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj mZ).map f = 0 :=
        hEven m hm
      rw [hf0, Ext.mk₀_zero, Ext.zero_comp, map_zero]; rfl
  refine ⟨L, inferInstance, inferInstance, ι, hGlobal, fun M m hm ↦ ?_⟩
  have hSquare : TopCat.ofHom (classifyingStageMap (torusMapOfRingHom ι N) M) ≫
        TopCat.ofHom (classifyingStageIncl (Fin N → Lˣ) M) =
      TopCat.ofHom (classifyingStageIncl (Fin N → Kˣ) M) ≫
        TopCat.ofHom (torusMapOfRingHom ι N).classifyingSpaceMap := by
    apply TopCat.ext; intro x
    exact ContinuousMap.congr_fun (classifyingStageIncl_comp_map (torusMapOfRingHom ι N) M) x
  have instIso : IsIso (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (classifyingStageIncl (Fin N → Lˣ) M)) (2 * m + 1)) :=
    isIso_singularCohomologyMap_classifyingStageIncl (Fin N → Lˣ) ℤ ℤ (M := M) (q := 2 * m + 1) hm
  have hNat : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingStageIncl (Fin N → Lˣ) M)) (2 * m + 1) ≫
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingStageMap (torusMapOfRingHom ι N) M)) (2 * m + 1) = 0 := by
    rw [← TopCat.singularCohomologyMap_comp, hSquare, TopCat.singularCohomologyMap_comp,
      hGlobal m, Limits.zero_comp]
  exact (cancel_epi (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    (TopCat.ofHom (classifyingStageIncl (Fin N → Lˣ) M)) (2 * m + 1))).mp
    (hNat.trans Limits.comp_zero.symm)

end TorusOddCohomologyKill

end PaperLib.Algebra.KTheory.QuillenFiniteField.BrauerLiftBase
