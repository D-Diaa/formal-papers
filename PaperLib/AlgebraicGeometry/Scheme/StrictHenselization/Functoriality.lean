module

public import PaperLib.AlgebraicGeometry.Scheme.StrictHenselization.Henselization
public import PaperLib.AlgebraicGeometry.Scheme.StrictHenselization.PointedEtaleStalk
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.RingTheory.StrictHenselization.Map

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.RingTheory.Etale.Field
import TauCeti.RingTheory.Henselian.Etale

/-!
# Functoriality, Étale Lifting Criteria, and Separation Witnesses for Strict Henselizations

This module develops contravariant functoriality for pointed étale stalks
(`Hom.pointedEtaleStalkMap`) and strict henselizations (`Hom.strictHenselizationMap`), proves the
étale lifting criteria for separably closed pointed étale stalks and strict henselizations together
with the joint surjectivity criterion for étale covering families, and exhibits `Spec ℂ ⟶ Spec ℝ`
and `[Nontrivial]` separation witnesses.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.pointedEtaleStalkMap`,
  `AlgebraicGeometry.Scheme.Hom.pointedEtaleStalkMap_unique`,
  `AlgebraicGeometry.Scheme.Hom.existsUnique_pointedEtaleStalkMap`,
  `AlgebraicGeometry.Scheme.pointedEtaleStalkMap_id`,
  `AlgebraicGeometry.Scheme.pointedEtaleStalkMap_comp`,
  `AlgebraicGeometry.Scheme.Hom.exists_separableClosure_ringHom`,
  `AlgebraicGeometry.Scheme.Hom.strictHenselizationMap`,
  `AlgebraicGeometry.Scheme.Hom.strictHenselizationMap_unique`,
  `AlgebraicGeometry.Scheme.strictHenselizationMap_id`, and
  `AlgebraicGeometry.Scheme.strictHenselizationMap_comp`.
* `AlgebraicGeometry.Scheme.Hom.mem_range_iff_exists_lift_fromSpecPointedEtaleStalk`,
  `AlgebraicGeometry.Scheme.Hom.mem_range_iff_exists_lift_fromSpecStrictHenselization`, and
  `AlgebraicGeometry.Scheme.iUnion_range_eq_univ_iff_forall_exists_lift_fromSpecStrictHenselization`
  (étale lifting and covering criteria).
* `AlgebraicGeometry.Scheme.etale_Spec_complex_to_real`,
  `AlgebraicGeometry.Scheme.surjective_Spec_complex_to_real`,
  `AlgebraicGeometry.Scheme.exists_lift_fromSpecStrictHenselization_Spec_complex_to_real`,
  `AlgebraicGeometry.Scheme.not_exists_lift_fromSpecHenselization_Spec_complex_to_real`,
  `AlgebraicGeometry.Scheme.exists_nontrivial_etale_strictHenselization_separation`, and
  `AlgebraicGeometry.Scheme.exists_nontrivial_regular_and_nonregular_strictHenselization`.
-/

public section

open CategoryTheory IsLocalRing AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

section Helpers

private lemma evaluation_appLE_apply {X Y : Scheme.{u}} (f : X ⟶ Y) {W : Y.Opens} {V : X.Opens}
    (e : V ≤ f ⁻¹ᵁ W) (x : X) (hxV : x ∈ V) (hxW : f x ∈ W) (r : Γ(Y, W)) :
    X.evaluation V x hxV (f.appLE W V e r) =
      f.residueFieldMap x (Y.evaluation W (f x) hxW r) := by
  rw [Scheme.evaluation_naturality_apply, Scheme.Hom.appLE]; simp [Scheme.evaluation]

private lemma isLocalHom_commRingCat_comp {R S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T)
    [IsLocalHom f.hom] [IsLocalHom g.hom] : IsLocalHom (f ≫ g).hom := by
  rw [CommRingCat.hom_comp]; exact @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ ‹_› ‹_›

end Helpers

section PointedFunctoriality

private lemma stalk_square {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) {Ω Ψ : Type u} [Field Ω]
    [Field Ψ] [Algebra (X.residueField x) Ω] [Algebra (Y.residueField (f x)) Ψ] (φ : Ψ →+* Ω)
    (hφ : φ.comp (algebraMap (Y.residueField (f x)) Ψ) =
      (algebraMap (X.residueField x) Ω).comp (f.residueFieldMap x).hom) :
    φ.comp (algebraMap (Y.presheaf.stalk (f x)) Ψ) =
      (algebraMap (X.presheaf.stalk x) Ω).comp (f.stalkMap x).hom := by
  ext r
  have h1 := DFunLike.congr_fun hφ (Y.residue (f x) r)
  have h2 := congr($(Scheme.residue_residueFieldMap f x) r)
  simpa only [RingHom.comp_apply, algebraMap_stalk_of_residueField_apply,
    CommRingCat.comp_apply] using h1.trans (congrArg (algebraMap (X.residueField x) Ω) h2)

section SinglePointedMap

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) {Ω Ψ : Type u} [Field Ω] [Field Ψ]
  [Algebra (X.residueField x) Ω] [Algebra (Y.residueField (f x)) Ψ] (φ : Ψ →+* Ω)

/-- Functoriality of pointed étale stalks along `f : X ⟶ Y` and a compatible field map `φ`. -/
noncomputable def Hom.pointedEtaleStalkMap
    (hφ : φ.comp (algebraMap (Y.residueField (f x)) Ψ) =
      (algebraMap (X.residueField x) Ω).comp (f.residueFieldMap x).hom) :
    Y.pointedEtaleStalk (f x) Ψ ⟶ X.pointedEtaleStalk x Ω :=
  CommRingCat.ofHom (TauCeti.StrictHenselization.map (f.stalkMap x).hom φ (stalk_square f x φ hφ))

variable (hφ : φ.comp (algebraMap (Y.residueField (f x)) Ψ) =
  (algebraMap (X.residueField x) Ω).comp (f.residueFieldMap x).hom)

/-- Definitional unfolding of `f.pointedEtaleStalkMap x φ hφ`. -/
theorem Hom.pointedEtaleStalkMap_def
    (hstalk : φ.comp (algebraMap (Y.presheaf.stalk (f x)) Ψ) =
      (algebraMap (X.presheaf.stalk x) Ω).comp (f.stalkMap x).hom) :
    f.pointedEtaleStalkMap x φ hφ =
      CommRingCat.ofHom (TauCeti.StrictHenselization.map (f.stalkMap x).hom φ hstalk) := (rfl)

/-- Naturality of `toPointedEtaleStalk` with respect to `f.pointedEtaleStalkMap x φ hφ`. -/
@[reassoc (attr := simp)] theorem toPointedEtaleStalk_pointedEtaleStalkMap :
    Y.toPointedEtaleStalk (f x) Ψ ≫ f.pointedEtaleStalkMap x φ hφ =
      f.stalkMap x ≫ X.toPointedEtaleStalk x Ω := by
  rw [f.pointedEtaleStalkMap_def x φ hφ (stalk_square f x φ hφ)]; ext r
  exact TauCeti.StrictHenselization.map_algebraMap (f.stalkMap x).hom φ _ r

/-- Elementwise naturality of `f.pointedEtaleStalkMap x φ hφ` on images of
`Y.toPointedEtaleStalk (f x) Ψ`. -/
@[simp, grind =] theorem Hom.pointedEtaleStalkMap_toPointedEtaleStalk_apply
    (r : Y.presheaf.stalk (f x)) :
    f.pointedEtaleStalkMap x φ hφ (Y.toPointedEtaleStalk (f x) Ψ r) =
      X.toPointedEtaleStalk x Ω (f.stalkMap x r) :=
  congr($(toPointedEtaleStalk_pointedEtaleStalkMap f x φ hφ) r)

/-- Compatibility of `f.pointedEtaleStalkMap x φ hφ` with the evaluation maps to `Ψ` and `Ω`. -/
@[reassoc (attr := simp)] theorem Hom.pointedEtaleStalkMap_pointedEtaleStalkToTarget :
    f.pointedEtaleStalkMap x φ hφ ≫ X.pointedEtaleStalkToTarget x Ω =
      Y.pointedEtaleStalkToTarget (f x) Ψ ≫ CommRingCat.ofHom φ := by
  rw [f.pointedEtaleStalkMap_def x φ hφ (stalk_square f x φ hφ)]; ext z
  exact TauCeti.StrictHenselization.toTarget_map (f.stalkMap x).hom φ _ z

/-- Elementwise compatibility of `f.pointedEtaleStalkMap x φ hφ` with the target evaluations. -/
@[simp, grind =] theorem Hom.pointedEtaleStalkToTarget_pointedEtaleStalkMap_apply
    (z : Y.pointedEtaleStalk (f x) Ψ) :
    X.pointedEtaleStalkToTarget x Ω (f.pointedEtaleStalkMap x φ hφ z) =
      φ (Y.pointedEtaleStalkToTarget (f x) Ψ z) :=
  congr($(f.pointedEtaleStalkMap_pointedEtaleStalkToTarget x φ hφ) z)

/-- `f.pointedEtaleStalkMap x φ hφ` is a local ring homomorphism. -/
instance instIsLocalHomPointedEtaleStalkMap : IsLocalHom (f.pointedEtaleStalkMap x φ hφ).hom := by
  rw [f.pointedEtaleStalkMap_def x φ hφ (stalk_square f x φ hφ)]
  exact TauCeti.StrictHenselization.isLocalHom_map (f.stalkMap x).hom φ _

/-- Uniqueness of `f.pointedEtaleStalkMap x φ hφ`. -/
theorem Hom.pointedEtaleStalkMap_unique
    {g : Y.pointedEtaleStalk (f x) Ψ ⟶ X.pointedEtaleStalk x Ω}
    (hg : Y.toPointedEtaleStalk (f x) Ψ ≫ g = f.stalkMap x ≫ X.toPointedEtaleStalk x Ω)
    (hpt : g ≫ X.pointedEtaleStalkToTarget x Ω =
      Y.pointedEtaleStalkToTarget (f x) Ψ ≫ CommRingCat.ofHom φ) :
    g = f.pointedEtaleStalkMap x φ hφ := by
  rw [f.pointedEtaleStalkMap_def x φ hφ (stalk_square f x φ hφ)]; ext1
  exact TauCeti.StrictHenselization.map_unique (f.stalkMap x).hom φ _ g.hom
    (congrArg CommRingCat.Hom.hom hg) (congrArg CommRingCat.Hom.hom hpt)

/-- Naturality of `henselizationToPointedEtaleStalk` with respect to `f.henselizationMap x` and
`f.pointedEtaleStalkMap x φ hφ`. -/
@[reassoc (attr := simp)] theorem henselizationToPointedEtaleStalk_pointedEtaleStalkMap :
    Y.henselizationToPointedEtaleStalk (f x) Ψ ≫ f.pointedEtaleStalkMap x φ hφ =
      f.henselizationMap x ≫ X.henselizationToPointedEtaleStalk x Ω := by
  have : IsLocalHom (f.henselizationMap x ≫ X.henselizationToPointedEtaleStalk x Ω).hom :=
    isLocalHom_commRingCat_comp _ _
  apply henselization_hom_ext
  rw [toHenselization_henselizationToPointedEtaleStalk_assoc,
    toPointedEtaleStalk_pointedEtaleStalkMap, toHenselization_henselizationMap_assoc,
    toHenselization_henselizationToPointedEtaleStalk]

/-- Compatibility of `Spec.map (f.pointedEtaleStalkMap x φ hφ)` with `fromSpecPointedEtaleStalk`. -/
@[reassoc (attr := simp)] theorem Hom.SpecMap_pointedEtaleStalkMap_fromSpecPointedEtaleStalk :
    Spec.map (f.pointedEtaleStalkMap x φ hφ) ≫ Y.fromSpecPointedEtaleStalk (f x) Ψ =
      X.fromSpecPointedEtaleStalk x Ω ≫ f := by
  rw [fromSpecPointedEtaleStalk_def, fromSpecPointedEtaleStalk_def, ← Spec.map_comp_assoc,
    toPointedEtaleStalk_pointedEtaleStalkMap, Spec.map_comp_assoc,
    Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc]

end SinglePointedMap

/-- Universal characterization of `f.pointedEtaleStalkMap x φ hφ`. -/
theorem Hom.existsUnique_pointedEtaleStalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    {Ω Ψ : Type u} [Field Ω] [Field Ψ] [Algebra (X.residueField x) Ω]
    [Algebra (Y.residueField (f x)) Ψ] (φ : Ψ →+* Ω)
    (hφ : φ.comp (algebraMap (Y.residueField (f x)) Ψ) =
      (algebraMap (X.residueField x) Ω).comp (f.residueFieldMap x).hom) :
    ∃! g : Y.pointedEtaleStalk (f x) Ψ ⟶ X.pointedEtaleStalk x Ω,
      IsLocalHom g.hom ∧
        Y.toPointedEtaleStalk (f x) Ψ ≫ g = f.stalkMap x ≫ X.toPointedEtaleStalk x Ω ∧
        g ≫ X.pointedEtaleStalkToTarget x Ω =
          Y.pointedEtaleStalkToTarget (f x) Ψ ≫ CommRingCat.ofHom φ :=
  ⟨f.pointedEtaleStalkMap x φ hφ,
    ⟨inferInstance, toPointedEtaleStalk_pointedEtaleStalkMap f x φ hφ,
      f.pointedEtaleStalkMap_pointedEtaleStalkToTarget x φ hφ⟩,
    fun _ hg ↦ f.pointedEtaleStalkMap_unique x φ hφ hg.2.1 hg.2.2⟩

/-- Identity functoriality of `Hom.pointedEtaleStalkMap`. -/
@[simp, grind =] theorem pointedEtaleStalkMap_id (X : Scheme.{u}) (x : X) (Ω : Type u) [Field Ω]
    [hΩ : Algebra (X.residueField x) Ω]
    (hφ : (RingHom.id Ω).comp (@algebraMap (X.residueField ((𝟙 X : X ⟶ X) x)) Ω _ _ hΩ) =
      (algebraMap (X.residueField x) Ω).comp ((𝟙 X : X ⟶ X).residueFieldMap x).hom := by
        ext a; simp; rfl) :
    @Hom.pointedEtaleStalkMap X X (𝟙 X) x Ω Ω _ _ hΩ hΩ (RingHom.id Ω) hφ =
      𝟙 (X.pointedEtaleStalk x Ω) := by
  let : Algebra (X.residueField ((𝟙 X : X ⟶ X) x)) Ω := hΩ
  exact ((𝟙 X : X ⟶ X).pointedEtaleStalkMap_unique x (RingHom.id Ω) hφ (by simp) (by simp)).symm

/-- Contravariant composition functoriality of `Hom.pointedEtaleStalkMap`. -/
theorem pointedEtaleStalkMap_comp {X Y Z : Scheme.{u}} (f : Z ⟶ X) (g : X ⟶ Y) (z : Z)
    {Ω Ψ Χ : Type u} [Field Ω] [Field Ψ] [Field Χ]
    [Algebra (Z.residueField z) Ω] [Algebra (X.residueField (f z)) Ψ]
    [hΧ : Algebra (Y.residueField (g (f z))) Χ] (φ : Ψ →+* Ω) (ψ : Χ →+* Ψ)
    (hφ : φ.comp (algebraMap (X.residueField (f z)) Ψ) =
      (algebraMap (Z.residueField z) Ω).comp (f.residueFieldMap z).hom)
    (hψ : ψ.comp (algebraMap (Y.residueField (g (f z))) Χ) =
      (algebraMap (X.residueField (f z)) Ψ).comp (g.residueFieldMap (f z)).hom)
    (hcomp : (φ.comp ψ).comp (@algebraMap (Y.residueField ((f ≫ g) z)) Χ _ _ hΧ) =
      (algebraMap (Z.residueField z) Ω).comp ((f ≫ g).residueFieldMap z).hom := by
        ext a
        have ha : (f ≫ g).residueFieldMap z a = f.residueFieldMap z (g.residueFieldMap (f z) a) :=
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f g z)) a
        exact (congrArg φ (DFunLike.congr_fun hψ a)).trans
          ((DFunLike.congr_fun hφ _).trans
            (congrArg (algebraMap (Z.residueField z) Ω) ha.symm))) :
    @Hom.pointedEtaleStalkMap Z Y (f ≫ g) z Ω Χ _ _ _ hΧ (φ.comp ψ) hcomp =
      g.pointedEtaleStalkMap (f z) ψ hψ ≫ f.pointedEtaleStalkMap z φ hφ := by
  let : Algebra (Y.residueField ((f ≫ g) z)) Χ := hΧ
  symm; apply (f ≫ g).pointedEtaleStalkMap_unique z (φ.comp ψ) hcomp
  · change Y.toPointedEtaleStalk (g (f z)) Χ ≫
      (g.pointedEtaleStalkMap (f z) ψ hψ ≫ f.pointedEtaleStalkMap z φ hφ) =
      (f ≫ g).stalkMap z ≫ Z.toPointedEtaleStalk z Ω
    rw [toPointedEtaleStalk_pointedEtaleStalkMap_assoc, toPointedEtaleStalk_pointedEtaleStalkMap,
      Scheme.Hom.stalkMap_comp]; rfl
  · change (g.pointedEtaleStalkMap (f z) ψ hψ ≫ f.pointedEtaleStalkMap z φ hφ) ≫
      Z.pointedEtaleStalkToTarget z Ω =
      Y.pointedEtaleStalkToTarget (g (f z)) Χ ≫ CommRingCat.ofHom (φ.comp ψ)
    rw [Category.assoc, f.pointedEtaleStalkMap_pointedEtaleStalkToTarget,
      g.pointedEtaleStalkMap_pointedEtaleStalkToTarget_assoc, ← CommRingCat.ofHom_comp]

/-- Existence of a compatible embedding `SeparableClosure κ(f(x)) →+* SeparableClosure κ(x)`. -/
theorem Hom.exists_separableClosure_ringHom {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    ∃ φ : SeparableClosure (Y.residueField (f x)) →+* SeparableClosure (X.residueField x),
      φ.comp (algebraMap (Y.residueField (f x)) (SeparableClosure (Y.residueField (f x)))) =
        (algebraMap (X.residueField x) (SeparableClosure (X.residueField x))).comp
          (f.residueFieldMap x).hom := by
  let : Algebra (Y.residueField (f x)) (SeparableClosure (X.residueField x)) :=
    ((algebraMap (X.residueField x) (SeparableClosure (X.residueField x))).comp
      (f.residueFieldMap x).hom).toAlgebra
  let ψ : SeparableClosure (Y.residueField (f x)) →ₐ[Y.residueField (f x)]
      SeparableClosure (X.residueField x) := IsSepClosed.lift
  exact ⟨ψ.toRingHom, ψ.comp_algebraMap⟩

section StrictMap

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
  (φ : SeparableClosure (Y.residueField (f x)) →+* SeparableClosure (X.residueField x))

/-- Induced ring homomorphism `𝒪^sh_{Y, f(x)} ⟶ 𝒪^sh_{X, x}` on strict henselizations. -/
@[expose] noncomputable def Hom.strictHenselizationMap
    (hφ : φ.comp (algebraMap (Y.residueField (f x)) (SeparableClosure (Y.residueField (f x)))) =
      (algebraMap (X.residueField x) (SeparableClosure (X.residueField x))).comp
        (f.residueFieldMap x).hom) :
    Y.strictHenselization (f x) ⟶ X.strictHenselization x :=
  f.pointedEtaleStalkMap x φ hφ

variable
  (hφ : φ.comp (algebraMap (Y.residueField (f x)) (SeparableClosure (Y.residueField (f x)))) =
    (algebraMap (X.residueField x) (SeparableClosure (X.residueField x))).comp
      (f.residueFieldMap x).hom)

/-- Definitional unfolding of `f.strictHenselizationMap x φ hφ`. -/
theorem Hom.strictHenselizationMap_def :
    f.strictHenselizationMap x φ hφ = f.pointedEtaleStalkMap x φ hφ := rfl

/-- Naturality of `toStrictHenselization` with respect to `f.strictHenselizationMap x φ hφ`. -/
@[reassoc (attr := simp)] theorem toStrictHenselization_strictHenselizationMap :
    Y.toStrictHenselization (f x) ≫ f.strictHenselizationMap x φ hφ =
      f.stalkMap x ≫ X.toStrictHenselization x :=
  toPointedEtaleStalk_pointedEtaleStalkMap f x φ hφ

/-- Compatibility of `f.strictHenselizationMap x φ hφ` with the target evaluation maps. -/
@[reassoc (attr := simp)] theorem Hom.strictHenselizationMap_strictHenselizationToTarget :
    f.strictHenselizationMap x φ hφ ≫ X.strictHenselizationToTarget x =
      Y.strictHenselizationToTarget (f x) ≫ CommRingCat.ofHom φ :=
  f.pointedEtaleStalkMap_pointedEtaleStalkToTarget x φ hφ

/-- `f.strictHenselizationMap x φ hφ` is a local ring homomorphism. -/
instance instIsLocalHomStrictHenselizationMap :
    IsLocalHom (f.strictHenselizationMap x φ hφ).hom :=
  inferInstanceAs (IsLocalHom (f.pointedEtaleStalkMap x φ hφ).hom)

/-- Uniqueness of `f.strictHenselizationMap x φ hφ`. -/
theorem Hom.strictHenselizationMap_unique
    {g : Y.strictHenselization (f x) ⟶ X.strictHenselization x}
    (hg : Y.toStrictHenselization (f x) ≫ g = f.stalkMap x ≫ X.toStrictHenselization x)
    (hpt : g ≫ X.strictHenselizationToTarget x =
      Y.strictHenselizationToTarget (f x) ≫ CommRingCat.ofHom φ) :
    g = f.strictHenselizationMap x φ hφ :=
  f.pointedEtaleStalkMap_unique x φ hφ hg hpt

/-- Naturality of `henselizationToStrictHenselization` with respect to `f.henselizationMap x` and
`f.strictHenselizationMap x φ hφ`. -/
@[reassoc (attr := simp)] theorem henselizationToStrictHenselization_strictHenselizationMap :
    Y.henselizationToStrictHenselization (f x) ≫ f.strictHenselizationMap x φ hφ =
      f.henselizationMap x ≫ X.henselizationToStrictHenselization x :=
  henselizationToPointedEtaleStalk_pointedEtaleStalkMap f x φ hφ

/-- Compatibility of `Spec.map (f.strictHenselizationMap x φ hφ)` with
`fromSpecStrictHenselization`. -/
@[reassoc (attr := simp)] theorem Hom.SpecMap_strictHenselizationMap_fromSpecStrictHenselization :
    Spec.map (f.strictHenselizationMap x φ hφ) ≫ Y.fromSpecStrictHenselization (f x) =
      X.fromSpecStrictHenselization x ≫ f :=
  f.SpecMap_pointedEtaleStalkMap_fromSpecPointedEtaleStalk x φ hφ

end StrictMap

/-- Identity functoriality of `Hom.strictHenselizationMap`. -/
@[simp, grind =] theorem strictHenselizationMap_id (X : Scheme.{u}) (x : X)
    (hφ : (RingHom.id (SeparableClosure (X.residueField x))).comp
        (algebraMap (X.residueField ((𝟙 X : X ⟶ X) x))
          (SeparableClosure (X.residueField ((𝟙 X : X ⟶ X) x)))) =
      (algebraMap (X.residueField x) (SeparableClosure (X.residueField x))).comp
        ((𝟙 X : X ⟶ X).residueFieldMap x).hom := by ext a; simp; rfl) :
    (𝟙 X : X ⟶ X).strictHenselizationMap x
      (RingHom.id (SeparableClosure (X.residueField x))) hφ = 𝟙 (X.strictHenselization x) :=
  pointedEtaleStalkMap_id X x (SeparableClosure (X.residueField x)) hφ

/-- Contravariant composition functoriality of `Hom.strictHenselizationMap`. -/
theorem strictHenselizationMap_comp {X Y Z : Scheme.{u}} (f : Z ⟶ X) (g : X ⟶ Y) (z : Z)
    (φ : SeparableClosure (X.residueField (f z)) →+* SeparableClosure (Z.residueField z))
    (ψ : SeparableClosure (Y.residueField (g (f z))) →+* SeparableClosure (X.residueField (f z)))
    (hφ : φ.comp (algebraMap (X.residueField (f z)) _) =
      (algebraMap (Z.residueField z) _).comp (f.residueFieldMap z).hom)
    (hψ : ψ.comp (algebraMap (Y.residueField (g (f z))) _) =
      (algebraMap (X.residueField (f z)) _).comp (g.residueFieldMap (f z)).hom)
    (hcomp : (φ.comp ψ).comp (algebraMap (Y.residueField ((f ≫ g) z))
        (SeparableClosure (Y.residueField ((f ≫ g) z)))) =
      (algebraMap (Z.residueField z) _).comp ((f ≫ g).residueFieldMap z).hom := by
        ext a
        have ha : (f ≫ g).residueFieldMap z a = f.residueFieldMap z (g.residueFieldMap (f z) a) :=
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f g z)) a
        exact (congrArg φ (DFunLike.congr_fun hψ a)).trans
          ((DFunLike.congr_fun hφ _).trans
            (congrArg (algebraMap (Z.residueField z) _) ha.symm))) :
    (f ≫ g).strictHenselizationMap z (φ.comp ψ) hcomp =
      g.strictHenselizationMap (f z) ψ hψ ≫ f.strictHenselizationMap z φ hφ :=
  pointedEtaleStalkMap_comp f g z φ ψ hφ hψ hcomp

end PointedFunctoriality

section EtaleLifting

/-- **Étale Lifting Criterion for Separably Closed Pointed Étale Stalks.** Let `f : U ⟶ X` be an
étale morphism of schemes, `x : X`, and `Ω` a separably closed separable algebraic extension of
`κ(x)`. Then `x ∈ Set.range f` iff `X.fromSpecPointedEtaleStalk x Ω` lifts along `f`. -/
theorem Hom.mem_range_iff_exists_lift_fromSpecPointedEtaleStalk {U X : Scheme.{u}} (f : U ⟶ X)
    [Etale f] (x : X) (Ω : Type u) [Field Ω] [Algebra (X.residueField x) Ω]
    [Algebra.IsSeparable (X.residueField x) Ω] [IsSepClosed Ω] :
    x ∈ Set.range f ↔
      ∃ t : Spec (X.pointedEtaleStalk x Ω) ⟶ U, t ≫ f = X.fromSpecPointedEtaleStalk x Ω := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f u)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, huV, hVW⟩ :=
      U.isBasis_affineOpens.exists_subset_of_mem_open (show u ∈ f ⁻¹ᵁ W from hxW) (f ⁻¹ᵁ W).isOpen
    have e : V ≤ f ⁻¹ᵁ W := hVW
    have ha : (f.appLE W V e).hom.Etale :=
      HasRingHomProperty.appLE (P := @Etale) f ‹_› ⟨W, hW⟩ ⟨V, hV⟩ e
    let m := (f.residueFieldMap u).hom; dsimp at m; algebraize [m]
    let σ : U.residueField u →ₐ[X.residueField (f.base u)] Ω := IsSepClosed.lift
    let R := Γ(X, W); let A := Γ(U, V); let S := X.pointedEtaleStalk (f u) Ω
    let : Algebra R A := (f.appLE W V e).hom.toAlgebra
    let : Algebra R S := (X.presheaf.germ W (f u) hxW ≫ X.toPointedEtaleStalk (f u) Ω).hom.toAlgebra
    have : Algebra.Etale R A := ha
    let κInv : Ω →+* IsLocalRing.ResidueField S :=
      (X.pointedEtaleStalkResidueFieldEquiv (f u) Ω).symm.toRingHom
    let ρ : A →ₐ[R] IsLocalRing.ResidueField S :=
      { toRingHom := κInv.comp (σ.toRingHom.comp (U.evaluation V u huV).hom)
        commutes' r := by
          change (X.pointedEtaleStalkResidueFieldEquiv (f u) Ω).symm
            (σ (U.evaluation V u huV (f.appLE W V e r))) =
            IsLocalRing.residue S (X.toPointedEtaleStalk (f u) Ω (X.presheaf.germ W (f u) hxW r))
          rw [evaluation_appLE_apply f e u huV hxW r]
          have hσ : σ (f.residueFieldMap u (X.evaluation W (f u) hxW r)) =
              algebraMap (X.residueField (f u)) Ω
                (X.residue (f u) (X.presheaf.germ W (f u) hxW r)) :=
            σ.commutes (X.evaluation W (f u) hxW r)
          rw [hσ, ← X.pointedEtaleStalkToTarget_toPointedEtaleStalk_apply (f u) Ω
            (X.presheaf.germ W (f u) hxW r)]
          exact X.pointedEtaleStalkResidueFieldEquiv_symm_pointedEtaleStalkToTarget (f u) Ω _ }
    obtain ⟨χ, -⟩ := (TauCeti.HenselianLocalRing.comp_bijective_of_algebra
      (R := R) (S := S) (A := A)).2 ρ
    let χHom : A ⟶ S := CommRingCat.ofHom χ.toRingHom
    refine ⟨Spec.map χHom ≫ hV.fromSpec, ?_⟩
    have hStalk : X.fromSpecStalk (f u) = Spec.map (X.presheaf.germ W (f u) hxW) ≫ hW.fromSpec :=
      (hW.fromSpecStalk_eq_fromSpecStalk hxW).symm
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f hW hV e, ← Category.assoc,
      ← Spec.map_comp, fromSpecPointedEtaleStalk_def, hStalk, ← Category.assoc, ← Spec.map_comp]
    congr 2; ext r; exact χ.commutes r
  · rintro ⟨t, ht⟩
    refine ⟨t (closedPoint (X.pointedEtaleStalk x Ω)), ?_⟩
    calc
      f (t (closedPoint (X.pointedEtaleStalk x Ω)))
        = (t ≫ f) (closedPoint (X.pointedEtaleStalk x Ω)) := rfl
      _ = X.fromSpecPointedEtaleStalk x Ω (closedPoint (X.pointedEtaleStalk x Ω)) := by rw [ht]
      _ = x := X.fromSpecPointedEtaleStalk_closedPoint x Ω

/-- **Étale Lifting Criterion for Strict Henselizations.** For an étale morphism `f : U ⟶ X` and
`x : X`, `x ∈ Set.range f` if and only if `X.fromSpecStrictHenselization x` lifts along `f`. -/
theorem Hom.mem_range_iff_exists_lift_fromSpecStrictHenselization {U X : Scheme.{u}} (f : U ⟶ X)
    [Etale f] (x : X) :
    x ∈ Set.range f ↔
      ∃ t : Spec (X.strictHenselization x) ⟶ U, t ≫ f = X.fromSpecStrictHenselization x :=
  f.mem_range_iff_exists_lift_fromSpecPointedEtaleStalk x (SeparableClosure (X.residueField x))

/-- **Joint Surjectivity Criterion for Étale Covering Families.** A family `{fᵢ : Uᵢ ⟶ X}` of
étale morphisms is jointly surjective on underlying sets if and only if for every `x : X`,
`X.fromSpecStrictHenselization x` lifts to some `Uᵢ`. -/
theorem iUnion_range_eq_univ_iff_forall_exists_lift_fromSpecStrictHenselization {X : Scheme.{u}}
    {ι : Type*} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ X) [∀ i, Etale (f i)] :
    (⋃ i, Set.range (f i)) = Set.univ ↔
      ∀ x : X, ∃ (i : ι) (t : Spec (X.strictHenselization x) ⟶ U i),
        t ≫ f i = X.fromSpecStrictHenselization x := by
  rw [Set.eq_univ_iff_forall]; refine forall_congr' fun x ↦ ?_
  rw [Set.mem_iUnion]
  exact exists_congr fun i ↦ (f i).mem_range_iff_exists_lift_fromSpecStrictHenselization x

end EtaleLifting

section Witnesses

private lemma not_exists_ringHom_complex_to_real : ¬ Nonempty (ℂ →+* ℝ) := by
  rintro ⟨φ⟩
  have hsq : φ Complex.I * φ Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  exact absurd hsq (ne_of_gt (lt_of_lt_of_le neg_one_lt_zero (mul_self_nonneg (φ Complex.I))))

private lemma not_exists_hom_Spec_to_complex_of_residue_iso_real {S : CommRingCat.{0}}
    [IsLocalRing S] (e : IsLocalRing.ResidueField S ≃+* ℝ) :
    ¬ Nonempty (Spec S ⟶ Spec (.of ℂ)) := by
  rintro ⟨s⟩
  let ρ : CommRingCat.of ℂ ⟶ .of ℝ :=
    (Scheme.ΓSpecIso (.of ℂ)).inv ≫ s.appTop ≫ (Scheme.ΓSpecIso S).hom ≫
      CommRingCat.ofHom (IsLocalRing.residue S) ≫ CommRingCat.ofHom e.toRingHom
  exact not_exists_ringHom_complex_to_real ⟨ρ.hom⟩

private lemma isOpenImmersion_Spec_fst (A B : Type) [CommRing A] [CommRing B] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (RingHom.fst A B))) := by
  let : Algebra (A × B) A := (RingHom.fst A B).toAlgebra
  have : IsLocalization.Away ((1, 0) : A × B) A :=
    { map_units := by rintro ⟨_, n, rfl⟩; change IsUnit (((1, 0) ^ n : A × B).1); simp
      surj z := ⟨⟨(z, 0), 1⟩, mul_one z⟩
      exists_of_eq {a b} (hab : a.1 = b.1) :=
        ⟨⟨(1, 0), 1, pow_one _⟩, Prod.ext (by simp [hab]) (by simp)⟩ }
  exact IsOpenImmersion.of_isLocalization (R := A × B) (S := A) ((1, 0) : A × B)

/-- The affine morphism `Spec ℂ ⟶ Spec ℝ` induced by `algebraMap ℝ ℂ` is étale. -/
theorem etale_Spec_complex_to_real : Etale (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) := by
  have : Algebra.IsSeparable ℝ ℂ := Algebra.IsSeparable.of_integral ℝ ℂ
  have : Algebra.Etale ℝ ℂ := Algebra.Etale.of_isSeparable ℝ ℂ
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)

/-- The affine morphism `Spec ℂ ⟶ Spec ℝ` induced by `algebraMap ℝ ℂ` is surjective. -/
theorem surjective_Spec_complex_to_real :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) :=
  ⟨fun x ↦ ⟨closedPoint ℂ, Subsingleton.elim _ x⟩⟩

/-- At `x₀ = closedPoint ℝ`, `(Spec ℝ).fromSpecStrictHenselization x₀` lifts along
`Spec ℂ ⟶ Spec ℝ`. -/
theorem exists_lift_fromSpecStrictHenselization_Spec_complex_to_real :
    ∃ t : Spec ((Spec (.of ℝ)).strictHenselization (closedPoint ℝ)) ⟶ Spec (.of ℂ),
      t ≫ Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) =
        (Spec (.of ℝ)).fromSpecStrictHenselization (closedPoint ℝ) := by
  have := etale_Spec_complex_to_real; have := surjective_Spec_complex_to_real
  exact ((Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
    ).mem_range_iff_exists_lift_fromSpecStrictHenselization (closedPoint ℝ)).mp
      ((Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))).surjective (closedPoint ℝ))

/-- At `x₀ = closedPoint ℝ`, `(Spec ℝ).fromSpecHenselization x₀` admits *no* lift along
`Spec ℂ ⟶ Spec ℝ`. -/
theorem not_exists_lift_fromSpecHenselization_Spec_complex_to_real :
    ¬ ∃ s : Spec ((Spec (.of ℝ)).henselization (closedPoint ℝ)) ⟶ Spec (.of ℂ),
      s ≫ Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) =
        (Spec (.of ℝ)).fromSpecHenselization (closedPoint ℝ) := by
  rintro ⟨s, -⟩
  let e₁ : ↑((Spec (.of ℝ)).residueField (closedPoint ℝ)) ≃+* ℝ :=
    (Spec.residueFieldIsoOfField (closedPoint ℝ)).commRingCatIsoToRingEquiv
  exact not_exists_hom_Spec_to_complex_of_residue_iso_real
    (((Spec (.of ℝ)).henselizationResidueFieldEquiv (closedPoint ℝ)).symm.trans e₁) ⟨s⟩

/-- Domain-authentic `[Nontrivial]` separation witness on `X = Spec (ℝ × ℝ)`: there exist a
nontrivial scheme `X`, an étale morphism `g : U ⟶ X`, and distinct points `x₁ ≠ x₂` of `X` such
that `X.fromSpecStrictHenselization x₁` lifts along `g`, `X.fromSpecHenselization x₁` does not lift
along `g`, and `X.fromSpecStrictHenselization x₂` does not lift along `g`. -/
theorem exists_nontrivial_etale_strictHenselization_separation :
    ∃ (X U : Scheme.{0}) (_ : Nontrivial X) (g : U ⟶ X) (_ : Etale g) (x₁ x₂ : X),
      x₁ ≠ x₂ ∧
        (∃ t : Spec (X.strictHenselization x₁) ⟶ U, t ≫ g = X.fromSpecStrictHenselization x₁) ∧
        (¬ ∃ s : Spec (X.henselization x₁) ⟶ U, s ≫ g = X.fromSpecHenselization x₁) ∧
        (¬ ∃ t : Spec (X.strictHenselization x₂) ⟶ U,
          t ≫ g = X.fromSpecStrictHenselization x₂) := by
  let X : Scheme.{0} := Spec (.of (ℝ × ℝ)); let U : Scheme.{0} := Spec (.of ℂ)
  let c : Spec (.of ℝ) := closedPoint ℝ
  let j₁ : Spec (.of ℝ) ⟶ X := Spec.map (CommRingCat.ofHom (RingHom.fst ℝ ℝ))
  let j₂ : Spec (.of ℝ) ⟶ X := Spec.map (CommRingCat.ofHom (RingHom.snd ℝ ℝ))
  let f : U ⟶ Spec (.of ℝ) := Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
  let g : U ⟶ X := f ≫ j₁
  have : IsOpenImmersion j₁ := isOpenImmersion_Spec_fst ℝ ℝ
  have het_g : Etale g := MorphismProperty.comp_mem @Etale f j₁ etale_Spec_complex_to_real
    inferInstance
  have hx₁₂ : j₁ c ≠ j₂ c := fun h ↦ by
    have hm₁ : ((1, 0) : ℝ × ℝ) ∉ (j₁ c).asIdeal := by
      rw [Spec.map_apply]; exact c.isPrime.one_notMem
    have hm₂ : ((1, 0) : ℝ × ℝ) ∈ (j₂ c).asIdeal := by
      rw [Spec.map_apply]; exact zero_mem c.asIdeal
    exact hm₁ (h ▸ hm₂)
  have hlift₁ : ∃ t : Spec (X.strictHenselization (j₁ c)) ⟶ U,
      t ≫ g = X.fromSpecStrictHenselization (j₁ c) :=
    (g.mem_range_iff_exists_lift_fromSpecStrictHenselization (j₁ c)).mp
      ⟨closedPoint ℂ, by change j₁ (f (closedPoint ℂ)) = j₁ c; congr 1; subsingleton⟩
  have hnolift_h₁ : ¬ ∃ s : Spec (X.henselization (j₁ c)) ⟶ U,
      s ≫ g = X.fromSpecHenselization (j₁ c) := by
    rintro ⟨s, -⟩
    have : IsIso (j₁.residueFieldMap c) := inferInstance
    let eκ : ↑(X.residueField (j₁ c)) ≃+* ℝ :=
      ((asIso (j₁.residueFieldMap c)).trans
        (Spec.residueFieldIsoOfField c)).commRingCatIsoToRingEquiv
    exact not_exists_hom_Spec_to_complex_of_residue_iso_real
      ((X.henselizationResidueFieldEquiv (j₁ c)).symm.trans eκ) ⟨s⟩
  have hnolift_sh₂ : ¬ ∃ t : Spec (X.strictHenselization (j₂ c)) ⟶ U,
      t ≫ g = X.fromSpecStrictHenselization (j₂ c) := fun h ↦ by
    obtain ⟨u, hu⟩ := (g.mem_range_iff_exists_lift_fromSpecStrictHenselization (j₂ c)).mpr h
    have hu₁ : g u = j₁ c := by change j₁ (f u) = j₁ c; congr 1; subsingleton
    exact hx₁₂ (hu₁.symm.trans hu)
  refine ⟨X, U, ⟨⟨j₁ c, j₂ c, hx₁₂⟩⟩, g, het_g, j₁ c, j₂ c, hx₁₂, ?_⟩
  exact ⟨hlift₁, hnolift_h₁, hnolift_sh₂⟩

/-- Domain-authentic `[Nontrivial]` positive and negative regularity witness for strict
henselizations: on `X = Spec (ℤ × ℚ[ε]/(ε²))`, there exist distinct points `x₁, x₂ : X` such that
`X.strictHenselization x₁` is a regular local ring while `X.strictHenselization x₂` is not. -/
theorem exists_nontrivial_regular_and_nonregular_strictHenselization :
    ∃ (X : Scheme.{0}) (_ : Nontrivial X) (x₁ x₂ : X),
      IsRegularLocalRing (X.strictHenselization x₁) ∧
        ¬ IsRegularLocalRing (X.strictHenselization x₂) := by
  let D := TrivSqZeroExt ℚ ℚ
  let X : Scheme.{0} := Spec (.of (ℤ × D))
  obtain ⟨p₁, hp₁⟩ := exists_mem_regularLocus_spec_int
  obtain ⟨p₂, hp₂⟩ := exists_notMem_regularLocus_spec_trivSqZeroExt
  let i₁ : Spec (.of ℤ) ⟶ X := Spec.map (CommRingCat.ofHom (RingHom.fst ℤ D))
  let swapIso : Spec (.of (D × ℤ)) ≅ X :=
    Scheme.Spec.mapIso (RingEquiv.prodComm (R := ℤ) (S := D)).toCommRingCatIso.op
  let i₂ : Spec (.of D) ⟶ X := Spec.map (CommRingCat.ofHom (RingHom.fst D ℤ)) ≫ swapIso.hom
  have : IsOpenImmersion i₁ := isOpenImmersion_Spec_fst ℤ D
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (RingHom.fst D ℤ))) :=
    isOpenImmersion_Spec_fst D ℤ
  have : IsOpenImmersion i₂ := inferInstance
  have hx₁₂ : i₁ p₁ ≠ i₂ p₂ := fun h ↦ by
    have hm₁ : ((1, 0) : ℤ × D) ∉ (i₁ p₁).asIdeal := by
      rw [Spec.map_apply]; exact p₁.isPrime.one_notMem
    have hm₂ : ((1, 0) : ℤ × D) ∈ (i₂ p₂).asIdeal := by
      change ((1, 0) : ℤ × D) ∈ (Spec.map (CommRingCat.ofHom
        ((RingHom.fst D ℤ).comp (RingEquiv.prodComm (R := ℤ) (S := D)).toRingHom)) p₂).asIdeal
      rw [Spec.map_apply]; exact zero_mem p₂.asIdeal
    exact hm₁ (h ▸ hm₂)
  refine ⟨X, ⟨⟨i₁ p₁, i₂ p₂, hx₁₂⟩⟩, i₁ p₁, i₂ p₂, ?_, ?_⟩
  · rw [X.isRegularLocalRing_strictHenselization_iff, X.mem_regularLocus]
    exact (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion i₁ p₁).mpr
      ((Spec (.of ℤ)).mem_regularLocus.mp hp₁)
  · rw [X.isRegularLocalRing_strictHenselization_iff, X.mem_regularLocus]
    exact fun hreg ↦ hp₂ <| (Spec (.of D)).mem_regularLocus.mpr <|
      (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion i₂ p₂).mp hreg

end Witnesses

end AlgebraicGeometry.Scheme
