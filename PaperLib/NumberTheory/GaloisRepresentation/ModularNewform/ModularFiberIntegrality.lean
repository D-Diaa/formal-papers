module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularProperModel

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Scheme.Connected.Basic

/-!
# Geometric Integrality of `X₁(L)` in Characteristic `ℓ`

Using the smooth proper integral model `X1Model L ℓ h4 hℓL` and the Zariski connectedness theorem
`connectedSpace_fiber_of_isFinite_to_projectiveLine` from `ModularProperModel`, this module
constructs the base change `X1Fiber L ℓ h4 hℓL S` and proves that `Γ(X₁(L)_{𝔽_ℓ}, 𝒪) = 𝔽_ℓ`.
By flat base change it deduces that for every field `K` of characteristic `ℓ` (in particular
`ZMod ℓ` and `ResidueFieldAt Q`), `X1Fiber L ℓ h4 hℓL K` is integral, `Y1CoordRing K L` is an
integral domain, `Y1FunctionField K L` is an algebraic function field over `K`, and `K` is
integrally closed in `Y1FunctionField K L`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial TensorProduct
open scoped MonoidalCategory NumberField
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularRigidifier
open PaperLib.GaloisRepresentation.ModularNewform.ModularJLine
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinityChart
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinitySmooth
open PaperLib.GaloisRepresentation.ModularNewform.ModularProperModel

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularFiberIntegrality

/-! ### 1. Base Change `X1Fiber` and Geometric Integrality in Characteristic `ℓ` -/

section GeometricIntegrality

/-- Base change `X₁(L)_S = X₁(L)_{ℤ_{(ℓ)}} ×_{ℤ_{(ℓ)}} S` to any `ℤ_{(ℓ)}`-algebra `S`. -/
noncomputable abbrev X1Fiber (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] : Scheme.{0} :=
  Limits.pullback (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ)))
    (Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) S)))

/-- Projection `X1Fiber L ℓ h4 hℓL S ⟶ X1Model L ℓ h4 hℓL`. -/
noncomputable def x1FiberFst (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    X1Fiber L ℓ h4 hℓL S ⟶ X1Model L ℓ h4 hℓL :=
  pullback.fst _ _

theorem isPullback_x1Fiber (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    IsPullback (x1FiberFst L ℓ h4 hℓL S) (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S))
      (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ)))
      (Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) S))) :=
  IsPullback.of_hasPullback _ _

private theorem isProper_x1Fiber_aux (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    IsProper (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S)) :=
  MorphismProperty.of_isPullback (isPullback_x1Fiber L ℓ h4 hℓL S) inferInstance

instance isProper_x1Fiber (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    IsProper (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S)) :=
  isProper_x1Fiber_aux L ℓ h4 hℓL S

private theorem smooth_x1Fiber_aux (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    Smooth (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S)) :=
  MorphismProperty.of_isPullback (isPullback_x1Fiber L ℓ h4 hℓL S) inferInstance

instance smooth_x1Fiber (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    Smooth (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S)) :=
  smooth_x1Fiber_aux L ℓ h4 hℓL S

private theorem flat_x1Fiber_aux (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    Flat (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S)) :=
  inferInstance

instance flat_x1Fiber (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    Flat (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S)) :=
  flat_x1Fiber_aux L ℓ h4 hℓL S

/-- Finite `j`-line morphism `X₁(L)_S ⟶ ℙ¹_S` obtained by base change of `x1ToProjLine`. -/
noncomputable def x1FiberToProjLine (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    X1Fiber L ℓ h4 hℓL S ⟶ projectiveLine S :=
  (projectiveLine.isPullback_baseChangeProjection (ZLocAt ℓ) S).lift
    (x1FiberFst L ℓ h4 hℓL S ≫ x1ToProjLine L ℓ h4 hℓL)
    (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S))
    (by
      rw [Category.assoc]
      exact (isPullback_x1Fiber L ℓ h4 hℓL S).w)

instance isOver_x1FiberToProjLine (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    (x1FiberToProjLine L ℓ h4 hℓL S).IsOver (Spec (.of S)) :=
  ⟨IsPullback.lift_snd _ _ _ _⟩

theorem isPullback_x1FiberToProjLine (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    IsPullback (x1FiberFst L ℓ h4 hℓL S) (x1FiberToProjLine L ℓ h4 hℓL S)
      (x1ToProjLine L ℓ h4 hℓL) (projectiveLine.baseChangeProjection (ZLocAt ℓ) S) :=
  IsPullback.of_bot (by
      have h1 : x1FiberToProjLine L ℓ h4 hℓL S ≫ (projectiveLine S ↘ Spec (.of S)) =
          X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S) := IsPullback.lift_snd _ _ _ _
      have h2 : x1ToProjLine L ℓ h4 hℓL ≫ (projectiveLine (ZLocAt ℓ) ↘ Spec (.of (ZLocAt ℓ))) =
          X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ)) := by simp
      rw [h1, h2]
      exact isPullback_x1Fiber L ℓ h4 hℓL S)
    (IsPullback.lift_fst _ _ _ _).symm (projectiveLine.isPullback_baseChangeProjection (ZLocAt ℓ) S)

private theorem isFinite_x1FiberToProjLine_aux (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    IsFinite (x1FiberToProjLine L ℓ h4 hℓL S) :=
  MorphismProperty.of_isPullback (isPullback_x1FiberToProjLine L ℓ h4 hℓL S) inferInstance

instance isFinite_x1FiberToProjLine (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    IsFinite (x1FiberToProjLine L ℓ h4 hℓL S) :=
  isFinite_x1FiberToProjLine_aux L ℓ h4 hℓL S

/-- Open immersion `Spec (Y1CoordRing S L) ⟶ X1Fiber L ℓ h4 hℓL S` induced by base change of the
affine chart `x1ChartAffine`. -/
noncomputable def x1FiberAffineChart (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    Spec (.of (Y1CoordRing S L)) ⟶ X1Fiber L ℓ h4 hℓL S :=
  pullback.lift
    (Spec.map (CommRingCat.ofHom (y1CoordRingMap (algebraMap (ZLocAt ℓ) S) L h4)) ≫
      x1ChartAffine L ℓ h4 hℓL)
    (Spec.map (CommRingCat.ofHom (algebraMap S (Y1CoordRing S L))))
    (by
      rw [Category.assoc, x1ChartAffine_over, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext r
      exact y1CoordRingMap_algebraMap (algebraMap (ZLocAt ℓ) S) L h4 r)

@[reassoc]
theorem x1FiberAffineChart_over (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    x1FiberAffineChart L ℓ h4 hℓL S ≫ (X1Fiber L ℓ h4 hℓL S ↘ Spec (.of S)) =
      Spec.map (CommRingCat.ofHom (algebraMap S (Y1CoordRing S L))) :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem x1FiberAffineChart_comp_fst (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    x1FiberAffineChart L ℓ h4 hℓL S ≫ x1FiberFst L ℓ h4 hℓL S =
      Spec.map (CommRingCat.ofHom (y1CoordRingMap (algebraMap (ZLocAt ℓ) S) L h4)) ≫
        x1ChartAffine L ℓ h4 hℓL :=
  pullback.lift_fst _ _ _

theorem isPullback_x1FiberAffineChart (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    IsPullback (Spec.map (CommRingCat.ofHom (y1CoordRingMap (algebraMap (ZLocAt ℓ) S) L h4)))
      (x1FiberAffineChart L ℓ h4 hℓL S) (x1ChartAffine L ℓ h4 hℓL)
      (x1FiberFst L ℓ h4 hℓL S) := by
  have hchart := x1ChartAffine_over L ℓ h4 hℓL
  have houter : IsPullback
      (Spec.map (CommRingCat.ofHom (y1CoordRingMap (algebraMap (ZLocAt ℓ) S) L h4)))
      (Spec.map (CommRingCat.ofHom (algebraMap S (Y1CoordRing S L))))
      (Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) (Y1CoordRing (ZLocAt ℓ) L))))
      (Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) S))) := by
    let : Algebra (Y1CoordRing (ZLocAt ℓ) L) (Y1CoordRing S L) :=
      (y1CoordRingMap (algebraMap (ZLocAt ℓ) S) L h4).toAlgebra
    let : Algebra (ZLocAt ℓ) (Y1CoordRing S L) :=
      ((algebraMap S (Y1CoordRing S L)).comp (algebraMap (ZLocAt ℓ) S)).toAlgebra
    have : IsScalarTower (ZLocAt ℓ) S (Y1CoordRing S L) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower (ZLocAt ℓ) (Y1CoordRing (ZLocAt ℓ) L) (Y1CoordRing S L) :=
      IsScalarTower.of_algebraMap_eq fun r ↦
        (y1CoordRingMap_algebraMap (algebraMap (ZLocAt ℓ) S) L h4 r).symm
    have hpo : Algebra.IsPushout (ZLocAt ℓ) (Y1CoordRing (ZLocAt ℓ) L) S (Y1CoordRing S L) := by
      let e := y1CoordRingBaseChangeEquiv (ZLocAt ℓ) S L h4 (isUnit_natCast_zLocAt ℓ L hℓL)
      rw [Algebra.IsPushout.comm, Algebra.isPushout_iff]
      exact IsBaseChange.of_equiv e.toLinearEquiv fun x ↦ by
        change e ((1 : S) ⊗ₜ[ZLocAt ℓ] x) = y1CoordRingMap (algebraMap (ZLocAt ℓ) S) L h4 x
        rw [y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul]
    exact isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_iff_isPushout.mpr hpo)
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (isPullback_x1Fiber L ℓ h4 hℓL S)
  rw [hchart]
  change IsPullback _ (pullback.lift _ _ _ ≫ pullback.snd _ _) _ _
  rw [pullback.lift_snd]
  exact houter

private theorem isOpenImmersion_x1FiberAffineChart_aux (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    IsOpenImmersion (x1FiberAffineChart L ℓ h4 hℓL S) :=
  MorphismProperty.of_isPullback (isPullback_x1FiberAffineChart L ℓ h4 hℓL S) inferInstance

instance isOpenImmersion_x1FiberAffineChart (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (S : Type) [CommRing S] [Algebra (ZLocAt ℓ) S] :
    IsOpenImmersion (x1FiberAffineChart L ℓ h4 hℓL S) :=
  isOpenImmersion_x1FiberAffineChart_aux L ℓ h4 hℓL S

/-- Flat base change of global sections: if `S` is flat over `R` and `Γ(X, 𝒪) ≃ R` for a proper
scheme `X` over `Spec R`, then `Γ(X_S, 𝒪) ≃ S`. -/
theorem baseRingToGlobalSections_bijective_of_flat_baseChange {R S : Type} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] {X Y : Scheme.{0}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] [IsProper (X ↘ Spec (.of R))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (hΓ : Function.Bijective (baseRingToGlobalSections R X)) :
    Function.Bijective (baseRingToGlobalSections S Y) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of R))
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hpush : IsPushout (X ↘ Spec (.of R)).appTop
      (Spec.map (CommRingCat.ofHom (algebraMap R S))).appTop g.appTop
      (Y ↘ Spec (.of S)).appTop := by
    have h := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H (US := ⊤) (UT := ⊤)
      (UX := ⊤) (UY := ⊤) (by simp) (by simp) (by simp) (isAffineOpen_top _) (isAffineOpen_top _)
      isCompact_univ isQuasiSeparated_univ
    have happ {A B : Scheme.{0}} (u : A ⟶ B) : u.appLE ⊤ ⊤ (by simp) = u.appTop := u.appLE_eq_app
    simpa only [happ] using (isIso_pushoutSection_iff _ _ _ _).mp h
  have htop : Function.Bijective (X ↘ Spec (.of R)).appTop := by
    have hcomp : baseRingToGlobalSections R X =
        (X ↘ Spec (.of R)).appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom := by
      ext r; exact baseRingToGlobalSections_apply R X r
    rw [hcomp] at hΓ
    exact (Function.Bijective.of_comp_iff _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)).mp hΓ
  have : IsIso (X ↘ Spec (.of R)).appTop := (ConcreteCategory.isIso_iff_bijective _).mpr htop
  have : IsIso (Y ↘ Spec (.of S)).appTop := hpush.isIso_inr_of_isIso
  have htopY : Function.Bijective (Y ↘ Spec (.of S)).appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hcompY : baseRingToGlobalSections S Y =
      (Y ↘ Spec (.of S)).appTop.hom.comp (Scheme.ΓSpecIso (.of S)).inv.hom := by
    ext s; exact baseRingToGlobalSections_apply S Y s
  rw [hcompY]
  exact htopY.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of S)).inv)

/-- Base change of global sections along a flat base change `R → S` induces an isomorphism
`S ⊗[R] Γ(X, ⊤) ≃+* Γ(Y, ⊤)`. -/
private theorem exists_tensor_globalSections_equiv_of_flat_baseChange {R S : Type} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] {X Y : Scheme.{0}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] [IsProper (X ↘ Spec (.of R))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    [Algebra R Γ(X, ⊤)] (hAlgX : algebraMap R Γ(X, ⊤) = baseRingToGlobalSections R X) :
    Nonempty (S ⊗[R] Γ(X, ⊤) ≃+* Γ(Y, ⊤)) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of R))
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hpush : IsPushout (X ↘ Spec (.of R)).appTop
      (Spec.map (CommRingCat.ofHom (algebraMap R S))).appTop g.appTop
      (Y ↘ Spec (.of S)).appTop := by
    have h := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H (US := ⊤) (UT := ⊤)
      (UX := ⊤) (UY := ⊤) (by simp) (by simp) (by simp) (isAffineOpen_top _) (isAffineOpen_top _)
      isCompact_univ isQuasiSeparated_univ
    have happ {A B : Scheme.{0}} (u : A ⟶ B) : u.appLE ⊤ ⊤ (by simp) = u.appTop := u.appLE_eq_app
    simpa only [happ] using (isIso_pushoutSection_iff _ _ _ _).mp h
  let : Algebra S Γ(Y, ⊤) := (baseRingToGlobalSections S Y).toAlgebra
  let : Algebra R Γ(Y, ⊤) := ((baseRingToGlobalSections S Y).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S Γ(Y, ⊤) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra Γ(X, ⊤) Γ(Y, ⊤) := g.appTop.hom.toAlgebra
  have : IsScalarTower R Γ(X, ⊤) Γ(Y, ⊤) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [hAlgX]
    change baseRingToGlobalSections S Y (algebraMap R S r) =
      g.appTop (baseRingToGlobalSections R X r)
    rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply]
    have hnat : (Scheme.ΓSpecIso (.of S)).inv (algebraMap R S r) =
        (Spec.map (CommRingCat.ofHom (algebraMap R S))).appTop ((Scheme.ΓSpecIso (.of R)).inv r) :=
      ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R S))) r
    rw [hnat, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← H.w, Scheme.Hom.comp_appTop]
    rfl
  have hpush' : IsPushout (CommRingCat.ofHom (baseRingToGlobalSections R X))
      (CommRingCat.ofHom (algebraMap R S)) g.appTop
      (CommRingCat.ofHom (baseRingToGlobalSections S Y)) := by
    refine hpush.of_iso (Scheme.ΓSpecIso (.of R)) (Iso.refl _)
      (Scheme.ΓSpecIso (.of S)) (Iso.refl _) ?_ ?_ ?_ ?_
    · ext x
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, Iso.refl_hom, CommRingCat.hom_id,
        RingHom.id_apply, CommRingCat.hom_ofHom]
      rw [baseRingToGlobalSections_apply]
      have hinv : (Scheme.ΓSpecIso (.of R)).inv ((Scheme.ΓSpecIso (.of R)).hom x) = x :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).hom_inv_id x
      exact (congrArg (X ↘ Spec (.of R)).appTop hinv).symm
    · exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R S))
    · simp
    · ext x
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, Iso.refl_hom, CommRingCat.hom_id,
        RingHom.id_apply, CommRingCat.hom_ofHom]
      rw [baseRingToGlobalSections_apply]
      have hinv : (Scheme.ΓSpecIso (.of S)).inv ((Scheme.ΓSpecIso (.of S)).hom x) = x :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of S)).hom_inv_id x
      exact (congrArg (Y ↘ Spec (.of S)).appTop hinv).symm
  rw [← hAlgX] at hpush'
  have hAlg : Algebra.IsPushout R Γ(X, ⊤) S Γ(Y, ⊤) :=
    CommRingCat.isPushout_iff_isPushout.mp hpush'
  have : Algebra.IsPushout R S Γ(X, ⊤) Γ(Y, ⊤) := hAlg.symm
  exact ⟨(Algebra.IsPushout.equiv R S Γ(X, ⊤) Γ(Y, ⊤)).toRingEquiv⟩

/-- Canonical algebra map `ZLocAt ℓ →+* ZMod ℓ`. -/
noncomputable def zLocAtToZMod (ℓ : ℕ) [Fact ℓ.Prime] : ZLocAt ℓ →+* ZMod ℓ :=
  (residueFieldZLocAtEquivZMod ℓ).toRingHom.comp (IsLocalRing.residue (ZLocAt ℓ))

/-- Canonical algebra map `ZLocAt ℓ →+* ℤ_[ℓ]`. -/
noncomputable def zLocAtToPadicInt (ℓ : ℕ) [Fact ℓ.Prime] : ZLocAt ℓ →+* ℤ_[ℓ] :=
  IsLocalization.lift (M := (intPrimeIdeal ℓ).primeCompl) (g := Int.castRingHom ℤ_[ℓ])
    fun ⟨n, hn⟩ ↦ by
    have hu_loc : IsUnit (algebraMap ℤ (ZLocAt ℓ) n) :=
      IsLocalization.map_units (M := (intPrimeIdeal ℓ).primeCompl) (ZLocAt ℓ) ⟨n, hn⟩
    have hu_zmod : IsUnit (n : ZMod ℓ) := by
      have h := hu_loc.map (zLocAtToZMod ℓ)
      rwa [eq_intCast, map_intCast] at h
    have hne : PadicInt.toZMod (p := ℓ) (n : ℤ_[ℓ]) ≠ 0 := by
      rw [map_intCast]
      exact hu_zmod.ne_zero
    have hnotmem : (n : ℤ_[ℓ]) ∉ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
      rw [← PadicInt.ker_toZMod]
      exact hne
    exact IsLocalRing.notMem_maximalIdeal.mp hnotmem

private theorem zLocAtToZMod_eq_comp_padicInt (ℓ : ℕ) [Fact ℓ.Prime] :
    zLocAtToZMod ℓ = PadicInt.toZMod.comp (zLocAtToPadicInt ℓ) := by
  apply IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl
  ext n
  have h1 : zLocAtToPadicInt ℓ (algebraMap ℤ (ZLocAt ℓ) n) = (n : ℤ_[ℓ]) :=
    IsLocalization.lift_eq _ n
  have h2 : zLocAtToZMod ℓ (algebraMap ℤ (ZLocAt ℓ) n) = (n : ZMod ℓ) := by
    rw [eq_intCast, map_intCast]
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, h1, h2, map_intCast]

@[simp]
theorem padicInt_toZMod_zLocAtToPadicInt (ℓ : ℕ) [Fact ℓ.Prime] (x : ZLocAt ℓ) :
    PadicInt.toZMod (zLocAtToPadicInt ℓ x) = zLocAtToZMod ℓ x := by
  rw [zLocAtToZMod_eq_comp_padicInt, RingHom.comp_apply]

/-- `ℤ_[ℓ]` is flat over `ℤ_{(ℓ)}` (being torsion-free over the Dedekind domain `ℤ_{(ℓ)}`). -/
private theorem flat_zLocAtToPadicInt (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra (ZLocAt ℓ) ℤ_[ℓ]] (hAlg : algebraMap (ZLocAt ℓ) ℤ_[ℓ] = zLocAtToPadicInt ℓ) :
    Module.Flat (ZLocAt ℓ) ℤ_[ℓ] := by
  have hinj : Function.Injective (algebraMap (ZLocAt ℓ) ℤ_[ℓ]) := by
    rw [hAlg]
    intro x y hxy
    obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj (intPrimeIdeal ℓ).primeCompl x
    obtain ⟨⟨b, t⟩, hb⟩ := IsLocalization.surj (intPrimeIdeal ℓ).primeCompl y
    have h1 : (a : ℤ_[ℓ]) * (t : ℤ_[ℓ]) = (b : ℤ_[ℓ]) * (s : ℤ_[ℓ]) := by
      have hm := congrArg (fun z : ℤ_[ℓ] ↦ z * (s : ℤ_[ℓ]) * (t : ℤ_[ℓ])) hxy
      have hcast (n : ℤ) : zLocAtToPadicInt ℓ (algebraMap ℤ (ZLocAt ℓ) n) = (n : ℤ_[ℓ]) :=
        IsLocalization.lift_eq _ n
      have hxa : zLocAtToPadicInt ℓ x * (s : ℤ_[ℓ]) = (a : ℤ_[ℓ]) := by
        rw [← hcast s, ← map_mul, ha, hcast]
      have hyb : zLocAtToPadicInt ℓ y * (t : ℤ_[ℓ]) = (b : ℤ_[ℓ]) := by
        rw [← hcast t, ← map_mul, hb, hcast]
      calc (a : ℤ_[ℓ]) * (t : ℤ_[ℓ])
          = zLocAtToPadicInt ℓ x * (s : ℤ_[ℓ]) * (t : ℤ_[ℓ]) := by rw [hxa]
        _ = zLocAtToPadicInt ℓ y * (s : ℤ_[ℓ]) * (t : ℤ_[ℓ]) := hm
        _ = (b : ℤ_[ℓ]) * (s : ℤ_[ℓ]) := by rw [mul_right_comm, hyb]
    have hab : a * (t : ℤ) = b * (s : ℤ) := Int.cast_injective (by exact_mod_cast h1)
    have hu_s : IsUnit (algebraMap ℤ (ZLocAt ℓ) s) :=
      IsLocalization.map_units (M := (intPrimeIdeal ℓ).primeCompl) (ZLocAt ℓ) s
    have hu_t : IsUnit (algebraMap ℤ (ZLocAt ℓ) t) :=
      IsLocalization.map_units (M := (intPrimeIdeal ℓ).primeCompl) (ZLocAt ℓ) t
    apply (hu_s.mul hu_t).mul_right_cancel
    rw [← mul_assoc, ha, ← map_mul, hab, map_mul, ← hb]; ring
  have : Module.IsTorsionFree (ZLocAt ℓ) ℤ_[ℓ] :=
    Module.IsTorsionFree.of_smul_eq_zero fun {r b} hrb ↦ by
      rw [Algebra.smul_def, mul_eq_zero] at hrb
      exact hrb.imp (fun hr ↦ hinj (hr.trans (map_zero _).symm)) id
  exact inferInstance

/-- Lifting a monic polynomial `f : (ZMod ℓ)[X]` to a monic polynomial `F : ℤ_[ℓ][X]`. -/
private theorem exists_monic_lift_padicInt {ℓ : ℕ} [Fact ℓ.Prime] {f : (ZMod ℓ)[X]}
    (hf : f.Monic) : ∃ F : ℤ_[ℓ][X], F.Monic ∧ F.map PadicInt.toZMod = f := by
  let d := f.natDegree
  have hsurj : Function.Surjective (PadicInt.toZMod (p := ℓ)) := by
    intro z
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(n : ℤ_[ℓ]), map_intCast _ n⟩
  choose lift hlift using hsurj
  let F : ℤ_[ℓ][X] := Polynomial.X ^ d +
    ∑ i ∈ Finset.range d, Polynomial.C (lift (f.coeff i)) * Polynomial.X ^ i
  have hdeg_sum :
      (∑ i ∈ Finset.range d, Polynomial.C (lift (f.coeff i)) * Polynomial.X ^ i).degree <
        (d : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by simp : (⊥ : WithBot ℕ) < (d : WithBot ℕ))]
    intro i hi
    have hid : i < d := Finset.mem_range.mp hi
    exact (Polynomial.degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.mpr hid)
  have hF_monic : F.Monic :=
    (Polynomial.monic_X_pow d).add_of_left (by simpa [Polynomial.degree_X_pow] using hdeg_sum)
  refine ⟨F, hF_monic, ?_⟩
  ext i
  rw [Polynomial.coeff_map]
  by_cases hi : i < d
  · have hne : i ≠ d := Nat.ne_of_lt hi
    simp only [F, Polynomial.coeff_add, Polynomial.coeff_X_pow, hne, ite_false, zero_add,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range.mpr hi, ite_true, hlift]
  · by_cases hid : i = d
    · subst hid
      simp only [F, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_true,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range, lt_self_iff_false, ite_false, add_zero, map_one]
      exact hf.coeff_natDegree.symm
    · have hgt : d < i := by omega
      have hne : i ≠ d := (Nat.ne_of_lt hgt).symm
      simp only [F, Polynomial.coeff_add, Polynomial.coeff_X_pow, hne, ite_false, zero_add,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range, not_lt.mpr hgt.le, ite_false, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm

/-- A finite product of `I`-adically complete modules is `I`-adically complete. -/
private theorem isAdicComplete_pi {R : Type*} [CommRing R] (I : Ideal R)
    {ι : Type*} [Finite ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, IsAdicComplete I (M i)] : IsAdicComplete I (∀ i, M i) := by
  rw [isAdicComplete_iff]
  refine ⟨⟨fun {x} hx ↦ funext fun i ↦ IsHausdorff.haus' (I := I) (x i) fun n ↦ ?_⟩,
    ⟨fun f hf ↦ ?_⟩⟩
  · have hmem : x ∈ (I ^ n) • (⊤ : Submodule R (∀ j, M j)) := SModEq.zero.mp (hx n)
    rw [SModEq.zero]
    have h1 : x i ∈ Submodule.map (LinearMap.proj (R := R) (φ := M) i)
        ((I ^ n) • (⊤ : Submodule R (∀ j, M j))) := ⟨x, hmem, rfl⟩
    rw [Submodule.map_smul''] at h1
    exact Submodule.smul_mono le_rfl le_top h1
  · have hcomp (i : ι) : ∃ L : M i, ∀ n, f n i ≡ L [SMOD (I ^ n) • (⊤ : Submodule R (M i))] := by
      refine IsPrecomplete.prec' (I := I) (fun n ↦ f n i) fun {m n} hmn ↦ ?_
      have hmem : f m - f n ∈ (I ^ m) • (⊤ : Submodule R (∀ j, M j)) :=
        SModEq.sub_mem.mp (hf hmn)
      rw [SModEq.sub_mem]
      have h1 : f m i - f n i ∈ Submodule.map (LinearMap.proj (R := R) (φ := M) i)
          ((I ^ m) • (⊤ : Submodule R (∀ j, M j))) := ⟨f m - f n, hmem, rfl⟩
      rw [Submodule.map_smul''] at h1
      exact Submodule.smul_mono le_rfl le_top h1
    choose L hL using hcomp
    refine ⟨L, fun n ↦ SModEq.sub_mem.mpr ?_⟩
    classical
    let : Fintype ι := Fintype.ofFinite ι
    have hsum : f n - L = ∑ i : ι, LinearMap.single R M i (f n i - L i) := by
      ext j; simp [Finset.sum_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hi : f n i - L i ∈ (I ^ n) • (⊤ : Submodule R (M i)) := SModEq.sub_mem.mp (hL i n)
    have hmap : LinearMap.single R M i (f n i - L i) ∈
        Submodule.map (LinearMap.single R M i) ((I ^ n) • (⊤ : Submodule R (M i))) :=
      ⟨f n i - L i, hi, rfl⟩
    rw [Submodule.map_smul''] at hmap
    exact Submodule.smul_mono le_rfl le_top hmap

/-- For every `4 ≤ L` and prime `ℓ ∤ L`, the special fiber `X₁(L)_{𝔽_ℓ}` has constant global
functions: `Γ(X₁(L)_{𝔽_ℓ}, 𝒪) = 𝔽_ℓ`. -/
theorem baseRingToGlobalSections_bijective_x1Fiber_zmod (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    [Algebra (ZLocAt ℓ) (ZMod ℓ)] (hAlg : algebraMap (ZLocAt ℓ) (ZMod ℓ) = zLocAtToZMod ℓ) :
    Function.Bijective (baseRingToGlobalSections (ZMod ℓ) (X1Fiber L ℓ h4 hℓL (ZMod ℓ))) := by
  let : Algebra (ZLocAt ℓ) ℤ_[ℓ] := (zLocAtToPadicInt ℓ).toAlgebra
  have : Module.Flat (ZLocAt ℓ) ℤ_[ℓ] := flat_zLocAtToPadicInt ℓ rfl
  let XZp := X1Fiber L ℓ h4 hℓL ℤ_[ℓ]
  let XFp := X1Fiber L ℓ h4 hℓL (ZMod ℓ)
  have hΓZp : Function.Bijective (baseRingToGlobalSections ℤ_[ℓ] XZp) :=
    baseRingToGlobalSections_bijective_of_flat_baseChange (isPullback_x1Fiber L ℓ h4 hℓL ℤ_[ℓ])
      (baseRingToGlobalSections_bijective_x1Model L ℓ h4 hℓL)
  -- Identify `ℤ_[ℓ] ⧸ (ℓ) ≃+* ZMod ℓ` and pull back `XZp` to `XFp`
  have hker_toZMod : RingHom.ker (PadicInt.toZMod (p := ℓ)) = Ideal.span {(ℓ : ℤ_[ℓ])} := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    exact PadicInt.ker_toZMod
  have hsurj_toZMod : Function.Surjective (PadicInt.toZMod (p := ℓ)) := fun z ↦ by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(n : ℤ_[ℓ]), map_intCast _ n⟩
  let eZpMod : ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ≃+* ZMod ℓ :=
    (Ideal.quotEquivOfEq hker_toZMod.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj_toZMod)
  have _heZpMod_mk (z : ℤ_[ℓ]) : eZpMod (Ideal.Quotient.mk _ z) = PadicInt.toZMod z := rfl
  let : XFp.Over (Spec (.of (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}))) :=
    ⟨(XFp ↘ Spec (.of (ZMod ℓ))) ≫ Spec.map eZpMod.toCommRingCatIso.hom⟩
  have hcomp_Zp : PadicInt.toZMod.comp (algebraMap (ZLocAt ℓ) ℤ_[ℓ]) =
      algebraMap (ZLocAt ℓ) (ZMod ℓ) := by
    change PadicInt.toZMod.comp (zLocAtToPadicInt ℓ) = algebraMap (ZLocAt ℓ) (ZMod ℓ)
    rw [← zLocAtToZMod_eq_comp_padicInt ℓ, ← hAlg]
  have hpb_Fp : IsPullback
      (pullback.lift (x1FiberFst L ℓ h4 hℓL (ZMod ℓ))
        ((XFp ↘ Spec (.of (ZMod ℓ))) ≫ Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := ℓ))))
        (by
          rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp_Zp]
          exact (isPullback_x1Fiber L ℓ h4 hℓL (ZMod ℓ)).w))
      (XFp ↘ Spec (.of (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])})))
      (XZp ↘ Spec (.of ℤ_[ℓ]))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ])})))) := by
    have hcomp_quot : Spec.map eZpMod.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ])}))) =
        Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := ℓ))) := by
      rw [← Spec.map_comp]
      rfl
    refine IsPullback.of_right ?_ (by
        change pullback.lift _ _ _ ≫ (XZp ↘ Spec (.of ℤ_[ℓ])) =
          (XFp ↘ Spec (.of (ZMod ℓ))) ≫ Spec.map eZpMod.toCommRingCatIso.hom ≫
            Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ])})))
        rw [hcomp_quot]
        exact pullback.lift_snd _ _ _)
      (isPullback_x1Fiber L ℓ h4 hℓL ℤ_[ℓ])
    refine (isPullback_x1Fiber L ℓ h4 hℓL (ZMod ℓ)).of_iso (Iso.refl _) (Iso.refl _)
      (Scheme.Spec.mapIso eZpMod.toCommRingCatIso.op) (Iso.refl _)
      (by simp [x1FiberFst]) (by simp; rfl) (by simp) (by
        change Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) (ZMod ℓ))) ≫ 𝟙 _ =
          Spec.map eZpMod.toCommRingCatIso.hom ≫
            (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ])}))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) ℤ_[ℓ])))
        rw [Category.comp_id, ← Category.assoc, hcomp_quot, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, hcomp_Zp])
  have hZp_comp : IsAdicComplete (Ideal.span {(ℓ : ℤ_[ℓ])}) ℤ_[ℓ] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]; infer_instance
  have hConnFp : ConnectedSpace XFp :=
    connectedSpace_fiber_of_isFinite_to_projectiveLine
      (W := ℤ_[ℓ]) (π := (ℓ : ℤ_[ℓ])) PadicInt.p_nonunit
      (fun a b hab ↦ mul_left_cancel₀ (NeZero.ne (ℓ : ℤ_[ℓ])) hab)
      (x1FiberToProjLine L ℓ h4 hℓL ℤ_[ℓ]) hΓZp hpb_Fp
  -- `κ := Γ(XFp, ⊤)` is a finite field extension of `ZMod ℓ`
  have : IsRegular XFp := IsRegular.of_smooth (XFp ↘ Spec (.of (ZMod ℓ)))
  have : IsReduced XFp := inferInstance
  let κ := Γ(XFp, ⊤)
  let : Field κ := (XFp.isField_globalSections_of_isReduced_of_connectedSpace (ZMod ℓ)).toField
  let : Algebra (ZMod ℓ) κ := (baseRingToGlobalSections (ZMod ℓ) XFp).toAlgebra
  have hfin_κ : Module.Finite (ZMod ℓ) κ := by
    have hH0 := finite_cohomology_of_isFinite_to_projectiveLine (ZMod ℓ)
      (x1FiberToProjLine L ℓ h4 hℓL (ZMod ℓ)) (𝟙_ XFp.Modules) 0
    let e0 : Cohomology (𝟙_ XFp.Modules) 0 ≃ₗ[ZMod ℓ] κ :=
      (cohomologyZeroBaseLinearEquiv (ZMod ℓ) XFp (𝟙_ XFp.Modules)).trans
        { toFun s := s
          invFun s := s
          map_add' _ _ := rfl
          map_smul' _ _ := rfl
          left_inv _ := rfl
          right_inv _ := rfl }
    exact Module.Finite.equiv e0
  have : FiniteDimensional (ZMod ℓ) κ := hfin_κ
  -- Primitive element `α` of `κ / 𝔽_ℓ` and unramified lift `W = AdjoinRoot F` over `ℤ_[ℓ]`
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod ℓ) κ
  have hα_sub : Algebra.adjoin (ZMod ℓ) ({α} : Set κ) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral (R := ZMod ℓ) α).isAlgebraic, hα]
    rfl
  let f := minpoly (ZMod ℓ) α
  have hf_monic : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hf_irr : Irreducible f := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  obtain ⟨F, hF_monic, hF_map⟩ := exists_monic_lift_padicInt hf_monic
  let W := AdjoinRoot F
  let pb : PowerBasis ℤ_[ℓ] W := AdjoinRoot.powerBasis' hF_monic
  have : Module.Free ℤ_[ℓ] W := Module.Free.of_basis pb.basis
  have : Module.Finite ℤ_[ℓ] W := pb.finite
  have : Module.Flat ℤ_[ℓ] W := inferInstance
  have : IsNoetherianRing W := Algebra.FiniteType.isNoetherianRing ℤ_[ℓ] W
  have hregW : IsSMulRegular W (ℓ : W) := by
    intro a b hab
    dsimp only at hab
    have hab' : (ℓ : ℤ_[ℓ]) • a = (ℓ : ℤ_[ℓ]) • b := by
      simpa only [Algebra.smul_def, map_natCast] using hab
    have h1 := congrArg pb.basis.repr hab'
    apply pb.basis.repr.injective
    refine Finsupp.ext fun i ↦ ?_
    have hi := congrFun (congrArg DFunLike.coe h1) i
    rw [_root_.map_smul, _root_.map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul] at hi
    exact mul_left_cancel₀ (a := (ℓ : ℤ_[ℓ])) (NeZero.ne _) hi
  -- `W ≃ₗ[ℤ_[ℓ]] (Fin pb.dim → ℤ_[ℓ])` is `(ℓ)`-adically complete
  have hW_comp : IsAdicComplete (Ideal.span {(ℓ : W)}) W := by
    have hI : Ideal.span {(ℓ : W)} = (Ideal.span {(ℓ : ℤ_[ℓ])}).map (algebraMap ℤ_[ℓ] W) := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rw [hI]
    have hcomp_pi : IsAdicComplete (Ideal.span {(ℓ : ℤ_[ℓ])}) (Fin pb.dim → ℤ_[ℓ]) :=
      isAdicComplete_pi (Ideal.span {(ℓ : ℤ_[ℓ])}) (fun _ : Fin pb.dim ↦ ℤ_[ℓ])
    have hcomp_W : IsAdicComplete (Ideal.span {(ℓ : ℤ_[ℓ])}) W :=
      isAdicComplete_of_linearEquiv (Ideal.span {(ℓ : ℤ_[ℓ])}) pb.basis.equivFun.symm
    exact (IsAdicComplete.map_algebraMap_iff (Ideal.span {(ℓ : ℤ_[ℓ])}) W).mpr hcomp_W
  -- `W ⧸ (ℓ) ≃+* AdjoinRoot f ≃+* κ` (a field!), hence `(ℓ)` is maximal and `W` is local
  let eW_to_κ : W →+* κ := AdjoinRoot.lift ((algebraMap (ZMod ℓ) κ).comp PadicInt.toZMod) α (by
    rw [← Polynomial.eval₂_map, hF_map]
    exact minpoly.aeval (ZMod ℓ) α)
  have heW_surj : Function.Surjective eW_to_κ := fun z ↦ by
    have hz : z ∈ Algebra.adjoin (ZMod ℓ) {α} := by rw [hα_sub]; trivial
    obtain ⟨q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval (ZMod ℓ) α ▸ hz :
      z ∈ Set.range (Polynomial.aeval α))
    obtain ⟨Q, hQ⟩ := Polynomial.map_surjective PadicInt.toZMod hsurj_toZMod q
    refine ⟨AdjoinRoot.mk F Q, ?_⟩
    change Polynomial.eval₂ ((algebraMap (ZMod ℓ) κ).comp PadicInt.toZMod) α Q =
      Polynomial.eval₂ (algebraMap (ZMod ℓ) κ) α q
    rw [← Polynomial.eval₂_map, hQ]
  have heW_ker : RingHom.ker eW_to_κ = Ideal.span {(ℓ : W)} := by
    apply le_antisymm
    · intro w hw
      have hw_rep := (pb.basis.sum_repr w).symm
      have hev0 : Polynomial.eval₂ (algebraMap (ZMod ℓ) κ) α
          (∑ i : Fin pb.dim, Polynomial.C (PadicInt.toZMod (pb.basis.repr w i)) *
            Polynomial.X ^ (i : ℕ)) = 0 := by
        rw [Polynomial.eval₂_finsetSum]
        have h1 := congrArg eW_to_κ hw_rep
        rw [RingHom.mem_ker.mp hw, map_sum] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pb.basis_eq_pow, Algebra.smul_def, map_mul, map_pow, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
        congr 1
        · change ((algebraMap (ZMod ℓ) κ).comp PadicInt.toZMod) _ = eW_to_κ (AdjoinRoot.of F _)
          exact (AdjoinRoot.lift_of _).symm
        · congr 1
          change α = eW_to_κ (AdjoinRoot.root F)
          exact (AdjoinRoot.lift_root _).symm
      let q : (ZMod ℓ)[X] := ∑ i : Fin pb.dim,
        Polynomial.C (PadicInt.toZMod (pb.basis.repr w i)) * Polynomial.X ^ (i : ℕ)
      have hq_deg : q.natDegree < f.natDegree ∨ q = 0 := by
        by_cases hq0 : q = 0
        · exact Or.inr hq0
        · left
          have hdim : pb.dim = f.natDegree := by
            rw [AdjoinRoot.powerBasis'_dim, ← hF_map,
              hF_monic.natDegree_map (PadicInt.toZMod (p := ℓ))]
          have hlt : q.degree < (pb.dim : WithBot ℕ) := by
            refine (Polynomial.degree_sum_le _ _).trans_lt ?_
            rw [Finset.sup_lt_iff (by simp : (⊥ : WithBot ℕ) < (pb.dim : WithBot ℕ))]
            intro i _
            exact (Polynomial.degree_C_mul_X_pow_le (i : ℕ) _).trans_lt
              (WithBot.coe_lt_coe.mpr i.isLt)
          rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt, hdim] at hlt
          exact hlt
      have hq0 : q = 0 := by
        rcases hq_deg with hlt | h0
        · by_contra hne
          have hdvd : f ∣ q := minpoly.dvd (ZMod ℓ) α hev0
          exact not_le_of_gt hlt (Polynomial.natDegree_le_of_dvd hdvd hne)
        · exact h0
      have hdiv : ∀ i : Fin pb.dim, (ℓ : ℤ_[ℓ]) ∣ pb.basis.repr w i := fun i ↦ by
        have hci : q.coeff (i : ℕ) = 0 := by rw [hq0, Polynomial.coeff_zero]
        have hq_coeff : q.coeff (i : ℕ) = PadicInt.toZMod (pb.basis.repr w i) := by
          simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by
              exact ite_eq_right_iff.mpr fun h ↦ (hji (Fin.ext h.symm)).elim)
            (fun h ↦ (h (Finset.mem_univ i)).elim)]
          simp
        rw [hq_coeff] at hci
        exact Ideal.mem_span_singleton.mp (hker_toZMod ▸ hci)
      choose c hc using hdiv
      rw [Ideal.mem_span_singleton]
      refine ⟨∑ i : Fin pb.dim, algebraMap ℤ_[ℓ] W (c i) * pb.gen ^ (i : ℕ), ?_⟩
      rw [hw_rep, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pb.basis_eq_pow, Algebra.smul_def, hc i, map_mul, map_natCast, mul_assoc]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
      have : CharP κ ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) κ).injective ℓ
      exact CharP.cast_eq_zero κ ℓ
  have hmax_W : (Ideal.span {(ℓ : W)}).IsMaximal :=
    heW_ker ▸ RingHom.ker_isMaximal_of_surjective eW_to_κ heW_surj
  have : IsLocalRing W := isLocalRing_of_isAdicComplete_maximal (Ideal.span {(ℓ : W)})
  have hℓW_nu : ¬ IsUnit (ℓ : W) := fun hu ↦
    hmax_W.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self _) hu)
  -- Base change `X₁(L)` to `W` and apply Zariski connectedness to get `ConnectedSpace X_κ`
  let : Algebra (ZLocAt ℓ) W := ((algebraMap ℤ_[ℓ] W).comp (zLocAtToPadicInt ℓ)).toAlgebra
  have : Module.Flat (ZLocAt ℓ) W := RingHom.flat_algebraMap_iff.mp (RingHom.Flat.comp
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (ZLocAt ℓ) ℤ_[ℓ]))
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat ℤ_[ℓ] W)))
  let XW := X1Fiber L ℓ h4 hℓL W
  have hΓW : Function.Bijective (baseRingToGlobalSections W XW) :=
    baseRingToGlobalSections_bijective_of_flat_baseChange (isPullback_x1Fiber L ℓ h4 hℓL W)
      (baseRingToGlobalSections_bijective_x1Model L ℓ h4 hℓL)
  let : Algebra (ZLocAt ℓ) κ := ((algebraMap (ZMod ℓ) κ).comp (zLocAtToZMod ℓ)).toAlgebra
  let Xκ := X1Fiber L ℓ h4 hℓL κ
  let eWMod : W ⧸ Ideal.span {(ℓ : W)} ≃+* κ :=
    (Ideal.quotEquivOfEq heW_ker.symm).trans (RingHom.quotientKerEquivOfSurjective heW_surj)
  have heWMod_mk (w : W) : eWMod (Ideal.Quotient.mk _ w) = eW_to_κ w := rfl
  let : Xκ.Over (Spec (.of (W ⧸ Ideal.span {(ℓ : W)}))) :=
    ⟨(Xκ ↘ Spec (.of κ)) ≫ Spec.map eWMod.toCommRingCatIso.hom⟩
  have hcomp_Wκ : eW_to_κ.comp (algebraMap (ZLocAt ℓ) W) = algebraMap (ZLocAt ℓ) κ := by
    ext r
    change eW_to_κ (algebraMap ℤ_[ℓ] W (zLocAtToPadicInt ℓ r)) =
      algebraMap (ZMod ℓ) κ (zLocAtToZMod ℓ r)
    rw [zLocAtToZMod_eq_comp_padicInt ℓ]
    exact AdjoinRoot.lift_of _
  have hpb_κ : IsPullback
      (pullback.lift (x1FiberFst L ℓ h4 hℓL κ)
        ((Xκ ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom eW_to_κ))
        (by
          rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp_Wκ]
          exact (isPullback_x1Fiber L ℓ h4 hℓL κ).w))
      (Xκ ↘ Spec (.of (W ⧸ Ideal.span {(ℓ : W)})))
      (XW ↘ Spec (.of W))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(ℓ : W)})))) := by
    have hcomp_Wquot : Spec.map eWMod.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(ℓ : W)}))) =
        Spec.map (CommRingCat.ofHom eW_to_κ) := by
      rw [← Spec.map_comp]
      rfl
    refine IsPullback.of_right ?_ (by
        change pullback.lift _ _ _ ≫ (XW ↘ Spec (.of W)) =
          (Xκ ↘ Spec (.of κ)) ≫ Spec.map eWMod.toCommRingCatIso.hom ≫
            Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(ℓ : W)})))
        rw [hcomp_Wquot]
        exact pullback.lift_snd _ _ _)
      (isPullback_x1Fiber L ℓ h4 hℓL W)
    refine (isPullback_x1Fiber L ℓ h4 hℓL κ).of_iso (Iso.refl _) (Iso.refl _)
      (Scheme.Spec.mapIso eWMod.toCommRingCatIso.op) (Iso.refl _)
      (by simp [x1FiberFst]) (by simp; rfl) (by simp) (by
        change Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) κ)) ≫ 𝟙 _ =
          Spec.map eWMod.toCommRingCatIso.hom ≫
            (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(ℓ : W)}))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) W)))
        rw [Category.comp_id, ← Category.assoc, hcomp_Wquot, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, hcomp_Wκ])
  have hConnκ : ConnectedSpace Xκ :=
    connectedSpace_fiber_of_isFinite_to_projectiveLine
      (W := W) (π := (ℓ : W)) hℓW_nu hregW (x1FiberToProjLine L ℓ h4 hℓL W) hΓW hpb_κ
  -- `Γ(Xκ, ⊤) ≃+* κ ⊗[ZMod ℓ] κ` is a field, forcing `f.natDegree = 1`, hence `κ = ZMod ℓ`!
  have : IsRegular Xκ := IsRegular.of_smooth (Xκ ↘ Spec (.of κ))
  have : IsReduced Xκ := inferInstance
  have hField_Γκ : IsField Γ(Xκ, ⊤) :=
    Xκ.isField_globalSections_of_isReduced_of_connectedSpace κ
  have hcomp_Fpκ : (algebraMap (ZMod ℓ) κ).comp (algebraMap (ZLocAt ℓ) (ZMod ℓ)) =
      algebraMap (ZLocAt ℓ) κ := by
    rw [hAlg]; rfl
  have hpb_Fpκ : IsPullback
      (pullback.lift (x1FiberFst L ℓ h4 hℓL κ)
        ((Xκ ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap (ZMod ℓ) κ)))
        (by
          rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp_Fpκ]
          exact (isPullback_x1Fiber L ℓ h4 hℓL κ).w))
      (Xκ ↘ Spec (.of κ)) (XFp ↘ Spec (.of (ZMod ℓ)))
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod ℓ) κ))) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (isPullback_x1Fiber L ℓ h4 hℓL (ZMod ℓ))
    have hcompS : Spec.map (CommRingCat.ofHom (algebraMap (ZMod ℓ) κ)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) (ZMod ℓ))) =
        Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) κ)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp_Fpκ]
    simpa only [x1FiberFst, pullback.lift_fst, Category.assoc, hcompS] using
      isPullback_x1Fiber L ℓ h4 hℓL κ
  obtain ⟨eTensor⟩ := exists_tensor_globalSections_equiv_of_flat_baseChange hpb_Fpκ rfl
  have hDomain_tens : IsDomain (κ ⊗[ZMod ℓ] κ) := by
    let : Field (κ ⊗[ZMod ℓ] κ) := (eTensor.toMulEquiv.isField hField_Γκ).toField
    exact inferInstance
  -- Since `α` is a root of `f.map`, `(X - C α) * g = f.map`, so in the domain `κ ⊗ κ`
  -- the image `(1 ⊗ α - α ⊗ 1) * ... = 0` forces `α ∈ ZMod ℓ`, i.e., `f.natDegree = 1`!
  have hα_in : ∃ c : ZMod ℓ, algebraMap (ZMod ℓ) κ c = α := by
    have hdiv : (Polynomial.X - Polynomial.C α) ∣ f.map (algebraMap (ZMod ℓ) κ) :=
      Polynomial.dvd_iff_isRoot.mpr (by
        rw [Polynomial.IsRoot, Polynomial.eval_map]; exact minpoly.aeval _ α)
    obtain ⟨g, hg⟩ := hdiv
    let φ : κ[X] →+* κ ⊗[ZMod ℓ] κ :=
      Polynomial.eval₂RingHom (Algebra.TensorProduct.includeLeftRingHom) ((1 : κ) ⊗ₜ[ZMod ℓ] α)
    have hφ_f : φ (f.map (algebraMap (ZMod ℓ) κ)) = 0 := by
      change Polynomial.eval₂ Algebra.TensorProduct.includeLeftRingHom
        ((1 : κ) ⊗ₜ[ZMod ℓ] α) (f.map (algebraMap (ZMod ℓ) κ)) = 0
      rw [Polynomial.eval₂_map]
      have h2 : Algebra.TensorProduct.includeLeftRingHom.comp (algebraMap (ZMod ℓ) κ) =
          (Algebra.TensorProduct.includeRight (R := ZMod ℓ) (A := κ) (B := κ)).toRingHom.comp
            (algebraMap (ZMod ℓ) κ) := by
        ext c
        change (algebraMap (ZMod ℓ) κ c) ⊗ₜ[ZMod ℓ] (1 : κ) =
          (1 : κ) ⊗ₜ[ZMod ℓ] (algebraMap (ZMod ℓ) κ c)
        rw [← mul_one (algebraMap (ZMod ℓ) κ c), ← Algebra.smul_def, TensorProduct.smul_tmul,
          Algebra.smul_def, mul_one]
      rw [h2]
      change Polynomial.eval₂
        ((Algebra.TensorProduct.includeRight (R := ZMod ℓ) (A := κ) (B := κ)).toRingHom.comp
          (algebraMap (ZMod ℓ) κ))
        ((Algebra.TensorProduct.includeRight (R := ZMod ℓ) (A := κ) (B := κ)).toRingHom α) f = 0
      rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval (ZMod ℓ) α, map_zero]
    have hmul0 : φ (Polynomial.X - Polynomial.C α) * φ g = 0 := by
      rw [← map_mul, ← hg, hφ_f]
    rcases mul_eq_zero.mp hmul0 with hlin | hg0
    · -- `1 ⊗ α = α ⊗ 1` ⇒ `α ∈ ZMod ℓ`
      have hlin' : (1 : κ) ⊗ₜ[ZMod ℓ] α - α ⊗ₜ[ZMod ℓ] (1 : κ) = 0 := by
        simpa only [φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_X,
          Polynomial.eval₂_C, Algebra.TensorProduct.includeLeftRingHom_apply] using hlin
      have htmul : (1 : κ) ⊗ₜ[ZMod ℓ] α = α ⊗ₜ[ZMod ℓ] (1 : κ) := sub_eq_zero.mp hlin'
      obtain ⟨q, hq⟩ := Submodule.exists_isCompl (Submodule.span (ZMod ℓ) {(1 : κ)})
      let ψ : κ →ₗ[ZMod ℓ] ZMod ℓ :=
        (LinearEquiv.toSpanNonzeroSingleton (ZMod ℓ) κ (1 : κ) one_ne_zero).symm.toLinearMap.comp
          (Submodule.projectionOnto _ _ hq)
      have hψ1 : ψ 1 = 1 := by
        simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [Submodule.projectionOnto_apply_left hq ⟨1, Submodule.mem_span_singleton_self (1 : κ)⟩]
        exact (LinearEquiv.toSpanNonzeroSingleton (ZMod ℓ) κ (1 : κ) one_ne_zero).symm_apply_eq.mpr
          (by simp)
      have hret := congrArg (fun t ↦ TensorProduct.lid (ZMod ℓ) κ (LinearMap.rTensor κ ψ t)) htmul
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hψ1, one_smul] at hret
      exact ⟨ψ α, by rw [← mul_one (algebraMap (ZMod ℓ) κ (ψ α)), ← Algebra.smul_def, ← hret]⟩
    · -- `φ g = 0` contradicts `g.natDegree < f.natDegree`
      exfalso
      have hg_ne : g ≠ 0 := fun h0 ↦
        (hf_monic.map (algebraMap (ZMod ℓ) κ)).ne_zero (by rw [hg, h0, mul_zero])
      have hg_deg : g.natDegree < f.natDegree := by
        have hdeg := congrArg Polynomial.natDegree hg
        rw [hf_monic.natDegree_map, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hg_ne,
          Polynomial.natDegree_X_sub_C] at hdeg
        omega
      let pbκ := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ZMod ℓ) α)
      have hdim_κ : pbκ.dim = f.natDegree := IntermediateField.adjoin.powerBasis_dim _
      let eTop : IntermediateField.adjoin (ZMod ℓ) ({α} : Set κ) ≃ₐ[ZMod ℓ] κ :=
        (IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv
      let b : Module.Basis (Fin f.natDegree) (ZMod ℓ) κ :=
        (pbκ.basis.map eTop.toLinearEquiv).reindex (finCongr hdim_κ)
      have hb_apply (i : Fin f.natDegree) : b i = α ^ (i : ℕ) := by
        simp only [b, Module.Basis.reindex_apply, Module.Basis.map_apply, pbκ.basis_eq_pow,
          AlgEquiv.toLinearEquiv_apply, map_pow, eTop, AlgEquiv.trans_apply,
          IntermediateField.equivOfEq_apply]
        change (pbκ.gen : κ) ^ (((finCongr hdim_κ).symm i) : ℕ) = α ^ (i : ℕ)
        rw [IntermediateField.adjoin.powerBasis_gen]
        rfl
      have hsum : ∑ i ∈ Finset.range f.natDegree, (g.coeff i) ⊗ₜ[ZMod ℓ] (α ^ i) = 0 := by
        have hrepr := Polynomial.as_sum_range_C_mul_X_pow' g (n := f.natDegree) hg_deg
        have := congrArg φ hrepr
        rw [hg0, map_sum] at this
        simpa [φ, map_mul, map_pow, Algebra.TensorProduct.tmul_mul_tmul] using this.symm
      have hsum_fin : ∑ i : Fin f.natDegree, (g.coeff i.1) ⊗ₜ[ZMod ℓ] (b i) = 0 := by
        have h1 : ∑ i : Fin f.natDegree, (g.coeff i.1) ⊗ₜ[ZMod ℓ] (α ^ i.1) = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ g.coeff i ⊗ₜ[ZMod ℓ] (α ^ i))]
          exact hsum
        simpa only [hb_apply] using h1
      have hcoeff0 : ∀ i : Fin f.natDegree, g.coeff i.1 = 0 := fun i ↦ by
        have hret := congrArg (fun t ↦ TensorProduct.rid (ZMod ℓ) κ
          (LinearMap.lTensor κ (b.coord i) t)) hsum_fin
        rw [map_zero, map_zero, map_sum, map_sum] at hret
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply,
          Module.Basis.repr_self] at hret
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
              rw [Finsupp.single_eq_of_ne hji.symm, zero_smul])
            (fun h ↦ (h (Finset.mem_univ i)).elim), Finsupp.single_eq_same, one_smul] at hret
        exact hret
      exact hg_ne (by
        ext n
        by_cases hn : n < f.natDegree
        · exact hcoeff0 ⟨n, hn⟩
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  refine ⟨(algebraMap (ZMod ℓ) κ).injective, fun z ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hα_in
  have hz : z ∈ Algebra.adjoin (ZMod ℓ) {algebraMap (ZMod ℓ) κ c} := by rw [hα_sub]; trivial
  have hsub : Algebra.adjoin (ZMod ℓ) {algebraMap (ZMod ℓ) κ c} ≤ ⊥ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Algebra.mem_bot.mpr ⟨c, rfl⟩))
  exact Algebra.mem_bot.mp (hsub hz)

/-- Canonical ring homomorphism `ZLocAt ℓ →+* K` for any field `K` of characteristic `ℓ`. -/
noncomputable def zLocAtToCharP (K : Type) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ] :
    ZLocAt ℓ →+* K :=
  (ZMod.castHom dvd_rfl K).comp (zLocAtToZMod ℓ)

@[simp]
theorem zLocAtToCharP_zmod (ℓ : ℕ) [Fact ℓ.Prime] :
    zLocAtToCharP (ZMod ℓ) ℓ = zLocAtToZMod ℓ := by
  ext x
  simp [zLocAtToCharP]

/-- In any field `K` of characteristic `ℓ` with `ℓ ∤ L`, `(L : K)` is a unit. -/
theorem isUnit_natCast_of_charP (K : Type) [Field K] {L ℓ : ℕ} [CharP K ℓ]
    (hℓL : ¬ ℓ ∣ L) : IsUnit (L : K) :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ hℓL ((CharP.cast_eq_zero_iff K ℓ L).mp h0)

/-- For every field `K` of characteristic `ℓ` with `ℓ ∤ L`, the fiber `X₁(L)_K` is integral. -/
theorem isIntegral_x1Fiber_of_charP (K : Type) [Field K] {L ℓ : ℕ} [NeZero L] [Fact ℓ.Prime]
    [CharP K ℓ] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    [Algebra (ZLocAt ℓ) K] (hAlg : algebraMap (ZLocAt ℓ) K = zLocAtToCharP K ℓ) :
    IsIntegral (X1Fiber L ℓ h4 hℓL K) := by
  let : Algebra (ZLocAt ℓ) (ZMod ℓ) := (zLocAtToZMod ℓ).toAlgebra
  let : Algebra (ZMod ℓ) K := (ZMod.castHom dvd_rfl K).toAlgebra
  have htower : IsScalarTower (ZLocAt ℓ) (ZMod ℓ) K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [hAlg]; rfl
  let XFp := X1Fiber L ℓ h4 hℓL (ZMod ℓ)
  let XK := X1Fiber L ℓ h4 hℓL K
  have hpb : IsPullback
      (pullback.lift (x1FiberFst L ℓ h4 hℓL K)
        ((XK ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap (ZMod ℓ) K)))
        (by
          rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          have hcomp : (algebraMap (ZMod ℓ) K).comp (algebraMap (ZLocAt ℓ) (ZMod ℓ)) =
              algebraMap (ZLocAt ℓ) K := by
            ext r; exact (IsScalarTower.algebraMap_apply (ZLocAt ℓ) (ZMod ℓ) K r).symm
          rw [hcomp]
          exact (isPullback_x1Fiber L ℓ h4 hℓL K).w))
      (XK ↘ Spec (.of K)) (XFp ↘ Spec (.of (ZMod ℓ)))
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod ℓ) K))) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (isPullback_x1Fiber L ℓ h4 hℓL (ZMod ℓ))
    have hcomp : Spec.map (CommRingCat.ofHom (algebraMap (ZMod ℓ) K)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) (ZMod ℓ))) =
        Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) K)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply CommRingCat.hom_ext; ext r
      exact (IsScalarTower.algebraMap_apply (ZLocAt ℓ) (ZMod ℓ) K r).symm
    simpa only [x1FiberFst, pullback.lift_fst, Category.assoc, hcomp] using
      isPullback_x1Fiber L ℓ h4 hℓL K
  have hΓK : Function.Bijective (baseRingToGlobalSections K XK) :=
    baseRingToGlobalSections_bijective_of_flat_baseChange hpb
      (baseRingToGlobalSections_bijective_x1Fiber_zmod L ℓ h4 hℓL rfl)
  let eΓ : K ≃+* Γ(XK, ⊤) := RingEquiv.ofBijective (baseRingToGlobalSections K XK) hΓK
  let : Field Γ(XK, ⊤) := (eΓ.symm.toMulEquiv.isField (Field.toIsField K)).toField
  have : IsLocalRing Γ(XK, ⊤) := inferInstance
  have : ConnectedSpace XK := Scheme.connectedSpace_of_isLocalRing_Γ XK
  have : IsRegular XK := IsRegular.of_smooth (XK ↘ Spec (.of K))
  exact isIntegral_of_connected_of_isRegularLocalRing_stalk XK

/-- **Integrality of `Y1CoordRing K L` in characteristic `ℓ ∤ L`**: for every field `K` of
characteristic `ℓ` with `ℓ ∤ L` and `4 ≤ L`, `Y1CoordRing K L` is an integral domain. -/
theorem isDomain_y1CoordRing_of_charP (K : Type) [Field K] {L ℓ : ℕ} [NeZero L] [Fact ℓ.Prime]
    [CharP K ℓ] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) : IsDomain (Y1CoordRing K L) := by
  have : IsDomain (Y1CoordRing ℚ L) := ModularProperModel.isDomain_y1CoordRing_rat L h4
  let : Algebra (ZLocAt ℓ) K := (zLocAtToCharP K ℓ).toAlgebra
  have : IsIntegral (X1Fiber L ℓ h4 hℓL K) :=
    isIntegral_x1Fiber_of_charP K h4 hℓL rfl
  have hLK : IsUnit (L : K) := isUnit_natCast_of_charP K hℓL
  have hNontriv : Nontrivial (Y1CoordRing K L) :=
    (injective_y1JAlgHom K L h4 hLK).nontrivial
  have : Nonempty (Spec (.of (Y1CoordRing K L))) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mpr hNontriv
  have : IsIntegral (Spec (.of (Y1CoordRing K L))) :=
    isIntegral_of_isOpenImmersion (x1FiberAffineChart L ℓ h4 hℓL K)
  exact (affine_isIntegral_iff (.of (Y1CoordRing K L))).mp inferInstance

/-- `Y1CoordRing (ZMod ℓ) L` is an integral domain for every `4 ≤ L` and prime `ℓ ∤ L`. -/
theorem isDomain_y1CoordRing_zmod (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) : IsDomain (Y1CoordRing (ZMod ℓ) L) :=
  isDomain_y1CoordRing_of_charP (ZMod ℓ) h4 hℓL

/-- `Y1CoordRing (ResidueFieldAt Q) L` is an integral domain for every prime `Q` of `𝓞 ℚ̄` lying
over `(ℓ)` with `ℓ ∤ L` and `4 ≤ L`. -/
theorem isDomain_y1CoordRing_residueFieldAt {L ℓ : ℕ} [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] :
    IsDomain (Y1CoordRing (ResidueFieldAt Q) L) := by
  let _ : Q.IsMaximal := isMaximal_of_liesOver_prime Q (Fact.out : ℓ.Prime)
  let _ : Field (ResidueFieldAt Q) := Ideal.Quotient.field Q
  have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  exact isDomain_y1CoordRing_of_charP (ResidueFieldAt Q) h4 hℓL

/-- `Y1FunctionField K L` is an algebraic function field over any field `K` of char `ℓ ∤ L`. -/
theorem isFunctionField_y1FunctionField_of_charP (K : Type) [Field K] {L ℓ : ℕ} [NeZero L]
    [CharP K ℓ] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing K L)] :
    TauCeti.IsFunctionField K (ModularCurveReduction.Y1FunctionField K L) :=
  isFunctionField_y1FunctionField_of_isDomain K L h4 (isUnit_natCast_of_charP K hℓL)

/-- `Y1FunctionField (ZMod ℓ) L` is an algebraic function field over `ZMod ℓ`. -/
theorem isFunctionField_y1FunctionField_zmod (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing (ZMod ℓ) L)] :
    TauCeti.IsFunctionField (ZMod ℓ) (ModularCurveReduction.Y1FunctionField (ZMod ℓ) L) :=
  isFunctionField_y1FunctionField_of_charP (ZMod ℓ) h4 hℓL

/-- `Y1FunctionField (ResidueFieldAt Q) L` is an algebraic function field over `k_Q`. -/
theorem isFunctionField_y1FunctionField_residueFieldAt {L ℓ : ℕ} [NeZero L] [Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)] :
    let _ : Q.IsMaximal := isMaximal_of_liesOver_prime Q (Fact.out : ℓ.Prime)
    let _ : Field (ResidueFieldAt Q) := Ideal.Quotient.field Q
    TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L) := by
  let _ : Q.IsMaximal := isMaximal_of_liesOver_prime Q (Fact.out : ℓ.Prime)
  let _ : Field (ResidueFieldAt Q) := Ideal.Quotient.field Q
  have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  exact isFunctionField_y1FunctionField_of_charP (ResidueFieldAt Q) h4 hℓL

/-- Constant-field closure: over any field `k` whose algebraic closure `K` satisfies
`IsDomain (Y1CoordRing K L)`, `k` is integrally closed in `Y1FunctionField k L`. -/
theorem isIntegrallyClosedIn_y1FunctionField_of_algClosed {k K : Type} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] {L : ℕ} [NeZero L] (h4 : 4 ≤ L) (hLk : IsUnit (L : k))
    [IsDomain (Y1CoordRing k L)] [IsDomain (Y1CoordRing K L)] :
    IsIntegrallyClosedIn k (ModularCurveReduction.Y1FunctionField k L) := by
  have : IsIntegrallyClosed (Y1CoordRing k L) := isIntegrallyClosed_y1CoordRing (R := k) h4 hLk
  rw [isIntegrallyClosedIn_iff]
  refine ⟨(algebraMap k _).injective, fun {x} hx ↦ ?_⟩
  have hxY : _root_.IsIntegral (Y1CoordRing k L) x :=
    hx.tower_top (A := Y1CoordRing k L)
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxY
  have ha_int : _root_.IsIntegral k a := by
    obtain ⟨p, hpm, hp0⟩ := hx
    refine ⟨p, hpm, ?_⟩
    apply IsFractionRing.injective (Y1CoordRing k L) (ModularCurveReduction.Y1FunctionField k L)
    rw [map_zero, Polynomial.hom_eval₂, ha]
    change Polynomial.eval₂
      ((algebraMap (Y1CoordRing k L) (ModularCurveReduction.Y1FunctionField k L)).comp
        (algebraMap k (Y1CoordRing k L))) x p = 0
    rw [← IsScalarTower.algebraMap_eq k (Y1CoordRing k L)
      (ModularCurveReduction.Y1FunctionField k L)]
    exact hp0
  obtain ⟨c, hc⟩ := exists_algebraMap_of_isIntegral_y1CoordRing (k := k) (K := K) h4 hLk ha_int
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply k (Y1CoordRing k L), hc, ha]

/-- `K` is integrally closed in `Y1FunctionField K L` for every field `K` of char `ℓ ∤ L`. -/
theorem isIntegrallyClosedIn_y1FunctionField_of_charP (K : Type) [Field K] {L ℓ : ℕ} [NeZero L]
    [Fact ℓ.Prime] [CharP K ℓ] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing K L)] :
    IsIntegrallyClosedIn K (ModularCurveReduction.Y1FunctionField K L) := by
  have : CharP (AlgebraicClosure K) ℓ :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective ℓ
  have : IsDomain (Y1CoordRing (AlgebraicClosure K) L) :=
    isDomain_y1CoordRing_of_charP (AlgebraicClosure K) h4 hℓL
  exact isIntegrallyClosedIn_y1FunctionField_of_algClosed (k := K) (K := AlgebraicClosure K)
    h4 (isUnit_natCast_of_charP K hℓL)

/-- `ZMod ℓ` is integrally closed in `Y1FunctionField (ZMod ℓ) L` for every `4 ≤ L` and `ℓ ∤ L`. -/
theorem isIntegrallyClosedIn_y1FunctionField_zmod (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing (ZMod ℓ) L)] :
    IsIntegrallyClosedIn (ZMod ℓ) (ModularCurveReduction.Y1FunctionField (ZMod ℓ) L) :=
  isIntegrallyClosedIn_y1FunctionField_of_charP (ZMod ℓ) h4 hℓL

/-- `ℚ` is integrally closed in `Y1FunctionField ℚ L` for every `4 ≤ L`. -/
theorem isIntegrallyClosedIn_y1FunctionField_rat (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    [IsDomain (Y1CoordRing ℚ L)] :
    IsIntegrallyClosedIn ℚ (ModularCurveReduction.Y1FunctionField ℚ L) := by
  have : IsDomain (Y1CoordRing ℂ L) :=
    isDomain_y1CoordRing_of_ringHom_complex (RingHom.id ℂ) L h4
  exact isIntegrallyClosedIn_y1FunctionField_of_algClosed (k := ℚ) (K := ℂ) h4
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L)))

end GeometricIntegrality

end PaperLib.GaloisRepresentation.ModularNewform.ModularFiberIntegrality
