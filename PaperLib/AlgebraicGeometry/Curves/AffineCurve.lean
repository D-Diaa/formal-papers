module

public import PaperLib.AlgebraicGeometry.Normalization.Absolute
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import TauCeti.RingTheory.Conductor

import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.Scheme.IntegrallyClosed
import TauCeti.RingTheory.DedekindDomain.RamificationLocus
import TauCeti.RingTheory.UniversallyJapanese
import Mathlib.Algebra.Polynomial.Basic

/-!
# Affine Algebraic Curves over a Field: Local DVRs, Ramification, and Normalization

For a field `K` and a `K`-scheme `X`, an *affine algebraic curve* (`Scheme.IsAffineCurveOver`) is
an affine variety over `K` with `X.varietyDim K = 1`, and a *smooth affine curve*
(`Scheme.IsSmoothAffineCurveOver`) additionally satisfies `Smooth (X ↘ Spec (.of K))`. All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `AlgebraicGeometry.Scheme.IsAffineCurveOver`, `IsSmoothAffineCurveOver`,
  `coordRingSpecAlgEquiv`, `Hom.appTopAlgHomAffineCurve`, `isAffineCurveOver_spec_iff`,
  `isRegular_iff_isDedekindDomain_of_isAffineCurveOver`, `exists_dominant_to_affineLine`.
- `AlgebraicGeometry.Scheme.closedPointIdeal`, `existsUnique_isClosed_closedPointIdeal_eq`,
  `stalkSubalgebra`, `isDiscreteValuationRing_stalkSubalgebra`,
  `iInf_stalkSubalgebra_closedPoints_eq_bot`.
- `AlgebraicGeometry.Scheme.Hom.appTop_injective_of_isDominant`, `Hom.fractionRingMap`,
  `Hom.finiteDimensional_fractionRing`, `Hom.stalkSubalgebraMap`, `Hom.curveRamificationIdx`,
  `Hom.curveBranchLocus`, `Hom.finite_ramifiedClosedPoints`, `Hom.finite_curveBranchLocus`.
- `AlgebraicGeometry.Scheme.normalizationTopAlgEquiv`, `instIsAffineCurveOverNormalization`,
  `instIsSmoothAffineCurveOverNormalization`, `conductorIdeal`, `conductorIdeal_ne_bot`,
  `finiteDimensional_quotient_conductorIdeal`, `finiteDimensional_quotient_map_conductorIdeal`.
-/
public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped nonZeroDivisors
universe u
namespace AlgebraicGeometry
/-! ### Scoped base-ring algebra on global sections and coordinate-ring equivalences -/
section GlobalSectionsAlgebra
/-- Scoped `R`-algebra structure on `Γ(X, ⊤)` for `X` over `Spec (.of R)`. -/
noncomputable scoped instance (priority := 900) Scheme.globalSectionsBaseAlgebra
    (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] : Algebra R Γ(X, ⊤) :=
  (Scheme.Modules.baseRingToGlobalSections R X).toAlgebra
namespace Scheme
attribute [scoped instance] globalSectionsBaseAlgebra
/-- Evaluating `algebraMap R Γ(X, ⊤)` pulls `r : R` back along `X ↘ Spec (.of R)`. -/
theorem algebraMap_globalSections_apply (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (r : R) :
    algebraMap R Γ(X, ⊤) r = (X ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv r) :=
  Scheme.Modules.baseRingToGlobalSections_apply R X r
/-- Canonical `R`-algebra isomorphism `Γ(Spec (.of A), ⊤) ≃ₐ[R] A` for any `R`-algebra `A`. -/
noncomputable def coordRingSpecAlgEquiv (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] : Γ(Spec (.of A), ⊤) ≃ₐ[R] A :=
  AlgEquiv.ofRingEquiv (f := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv) fun r ↦ by
    rw [algebraMap_globalSections_apply, specOverSpec_over]
    have h := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))) r)
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
    change (Scheme.ΓSpecIso (.of A)).hom ((Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop
      ((Scheme.ΓSpecIso (.of R)).inv r)) = algebraMap R A r
    rw [← h, Iso.inv_hom_id_apply]; rfl
/-- Evaluating `coordRingSpecAlgEquiv` applies `(Scheme.ΓSpecIso (.of A)).hom`. -/
@[simp] theorem coordRingSpecAlgEquiv_apply (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] (f : Γ(Spec (.of A), ⊤)) :
    coordRingSpecAlgEquiv R A f = (Scheme.ΓSpecIso (.of A)).hom f := by rfl
/-- Evaluating `(coordRingSpecAlgEquiv R A).symm` applies `(Scheme.ΓSpecIso (.of A)).inv`. -/
@[simp] theorem coordRingSpecAlgEquiv_symm_apply (R : Type u) [CommRing R] (A : Type u)
    [CommRing A] [Algebra R A] (a : A) :
    (coordRingSpecAlgEquiv R A).symm a = (Scheme.ΓSpecIso (.of A)).inv a := by rfl
/-- `X.toSpecΓ : X ⟶ Spec (.of Γ(X, ⊤))` commutes with structure morphisms over `Spec (.of R)`. -/
theorem toSpecΓ_comp_over (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] :
    X.toSpecΓ ≫ (Spec (.of Γ(X, ⊤)) ↘ Spec (.of R)) = X ↘ Spec (.of R) := by
  rw [specOverSpec_over]
  have hring : CommRingCat.ofHom (algebraMap R Γ(X, ⊤)) =
      (Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appTop := by
    ext r; exact algebraMap_globalSections_apply R X r
  change X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, ⊤))) = X ↘ Spec (.of R)
  rw [hring, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    ← SpecMap_ΓSpecIso_hom, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.comp_id]
end Scheme
/-- `X.isoSpec.hom : X ⟶ Spec (.of Γ(X, ⊤))` is a morphism over `Spec (.of R)`. -/
scoped instance Scheme.instIsOverIsoSpecHom (R : Type u) [CommRing R]
    (X : Scheme.{u}) [IsAffine X] [X.Over (Spec (.of R))] :
    Scheme.Hom.IsOver (X.isoSpec.hom : X ⟶ Spec (.of Γ(X, ⊤))) (Spec (.of R)) :=
  ⟨Scheme.toSpecΓ_comp_over R X⟩
/-- `X.isoSpec.inv : Spec (.of Γ(X, ⊤)) ⟶ X` is a morphism over `Spec (.of R)`. -/
scoped instance Scheme.instIsOverIsoSpecInv (R : Type u) [CommRing R]
    (X : Scheme.{u}) [IsAffine X] [X.Over (Spec (.of R))] :
    Scheme.Hom.IsOver (X.isoSpec.inv : Spec (.of Γ(X, ⊤)) ⟶ X) (Spec (.of R)) :=
  ⟨by rw [← Scheme.toSpecΓ_comp_over R X]; exact Iso.inv_hom_id_assoc X.isoSpec _⟩
namespace Scheme
attribute [scoped instance] instIsOverIsoSpecHom instIsOverIsoSpecInv
namespace Hom
/-- Global-section pullback `f.appTop` along an `R`-morphism `f : X ⟶ Y` as an `R`-`AlgHom`. -/
noncomputable def appTopAlgHomAffineCurve (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] (f : X ⟶ Y)
    [Hom.IsOver f (Spec (.of R))] : Γ(Y, ⊤) →ₐ[R] Γ(X, ⊤) where
  __ := f.appTop.hom
  commutes' r := by
    change f.appTop (algebraMap R Γ(Y, ⊤) r) = algebraMap R Γ(X, ⊤) r
    rw [algebraMap_globalSections_apply, algebraMap_globalSections_apply,
      ← CommRingCat.comp_apply]
    have hover := congrArg Scheme.Hom.appTop (comp_over f (Spec (.of R)))
    rw [Scheme.Hom.comp_appTop] at hover
    exact congr($hover ((Scheme.ΓSpecIso (.of R)).inv r))
/-- Evaluating `f.appTopAlgHomAffineCurve R` applies `f.appTop`. -/
@[simp, grind =] theorem appTopAlgHom_apply_affine_curve (R : Type u) [CommRing R]
  {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] (f : X ⟶ Y)
    [Hom.IsOver f (Spec (.of R))] (g : Γ(Y, ⊤)) :
    f.appTopAlgHomAffineCurve R g = f.appTop g := by rfl
/-- `Hom.appTopAlgHomAffineCurve` sends `𝟙 X` to `AlgHom.id R Γ(X, ⊤)`. -/
@[simp] theorem appTopAlgHom_id (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] : Hom.appTopAlgHomAffineCurve R (𝟙 X) = AlgHom.id R Γ(X, ⊤) := by
      ext; simp
/-- `Hom.appTopAlgHomAffineCurve` reverses composition of `R`-scheme morphisms. -/
@[simp] theorem appTopAlgHom_comp (R : Type u) [CommRing R] {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] [Scheme.Over Z (Spec (.of R))]
    (f : X ⟶ Y) (g : Y ⟶ Z) [Hom.IsOver f (Spec (.of R))] [Hom.IsOver g (Spec (.of R))] :
    (f ≫ g).appTopAlgHomAffineCurve R =
      (f.appTopAlgHomAffineCurve R).comp (g.appTopAlgHomAffineCurve R) := by
  ext x; exact CommRingCat.comp_apply (g.app ⊤) (f.app ⊤) x
end Hom
end Scheme
end GlobalSectionsAlgebra
namespace Scheme
/-! ### Affine curves, coordinate rings, smoothness, regularity, and the affine line -/
section AffineCurves
variable {X : Scheme.{u}}
private theorem isDominant_specMap_of_injective {A B : CommRingCat.{u}} [IsDomain A] [IsDomain B]
    (f : A ⟶ B) (hf : Function.Injective f.hom) : IsDominant (Spec.map f) := by
  have : IsIntegral (Spec A) := (affine_isIntegral_iff A).mpr inferInstance
  have : IsIntegral (Spec B) := (affine_isIntegral_iff B).mpr inferInstance
  rw [isDominant_iff_genericPoint_eq, genericPoint_eq_bot_of_affine,
    genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext; ext a
  change f a ∈ (⊥ : Ideal B) ↔ a ∈ (⊥ : Ideal A); simp only [Ideal.mem_bot]
  exact ⟨fun h ↦ hf (h.trans (map_zero f.hom).symm), fun h ↦ h ▸ map_zero f.hom⟩
/-- An affine algebraic curve over a field `K` is an affine variety over `K` of dimension `1`. -/
class IsAffineCurveOver (K : Type u) [Field K] [X.Over (Spec (.of K))] : Prop
    extends X.IsAffineVarietyOver K where
  /-- An affine curve over `K` has algebraic dimension `1`. -/
  varietyDim_eq_one :
    have : IsIntegral X := toIsAffineVarietyOver.toIsIntegral
    X.varietyDim K = 1
/-- A smooth affine curve over `K` is an affine curve whose structure morphism is smooth. -/
class IsSmoothAffineCurveOver (K : Type u) [Field K] [X.Over (Spec (.of K))] : Prop
    extends X.IsAffineCurveOver K, Smooth (X ↘ Spec (.of K))
namespace IsSmoothAffineCurveOver
/-- Every smooth affine curve over `K` is a smooth variety over `K`. -/
instance toIsSmoothVarietyOver (K : Type u) {instK : Field K}
    {instO : X.Over (Spec (@CommRingCat.of K instK.toCommRing))}
    [hX : @IsSmoothAffineCurveOver X K instK instO] : @IsSmoothVarietyOver X K instK instO :=
  let _ := instK; let _ := instO
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : Smooth (X ↘ Spec (.of K)) := hX.toSmooth
  ⟨⟩
end IsSmoothAffineCurveOver
/-- Characterization of `IsAffineCurveOver` on an integral `K`-scheme. -/
@[simp, grind =] theorem isAffineCurveOver_iff (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [IsIntegral X] : X.IsAffineCurveOver K ↔ X.IsAffineVarietyOver K ∧ X.varietyDim K = 1 :=
  ⟨fun h ↦ ⟨h.toIsAffineVarietyOver, h.varietyDim_eq_one⟩, fun ⟨_, hd⟩ ↦ ⟨hd⟩⟩
/-- Characterization of `IsSmoothAffineCurveOver` on a `K`-scheme. -/
@[simp, grind =] theorem isSmoothAffineCurveOver_iff (K : Type u) [Field K]
    [X.Over (Spec (.of K))] :
    X.IsSmoothAffineCurveOver K ↔ X.IsAffineCurveOver K ∧ Smooth (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsAffineCurveOver, h.toSmooth⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩
/-- Every affine curve `X` over `K` satisfies `X.varietyDim K = 1`. -/
theorem IsAffineCurveOver.varietyDim_eq (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [hX : X.IsAffineCurveOver K] :
    have : IsIntegral X := hX.toIsIntegral
    X.varietyDim K = 1 := hX.varietyDim_eq_one
/-- Being an affine curve over `K` is invariant under isomorphisms of `K`-schemes. -/
theorem isAffineCurveOver_iff_of_iso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] : X'.IsAffineCurveOver K ↔ X.IsAffineCurveOver K := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : IsIntegral X' := h.toIsIntegral
    have hA : X.IsAffineVarietyOver K :=
      (isAffineVarietyOver_iff_of_iso K e).mp h.toIsAffineVarietyOver
    have : IsIntegral X := hA.toIsIntegral
    exact ⟨(varietyDim_eq_of_iso K e).symm.trans h.varietyDim_eq_one⟩
  · have : IsIntegral X := h.toIsIntegral
    have hA : X'.IsAffineVarietyOver K :=
      (isAffineVarietyOver_iff_of_iso K e).mpr h.toIsAffineVarietyOver
    have : IsIntegral X' := hA.toIsIntegral
    exact ⟨(varietyDim_eq_of_iso K e).trans h.varietyDim_eq_one⟩
/-- Being a smooth affine curve over `K` is invariant under isomorphisms of `K`-schemes. -/
theorem isSmoothAffineCurveOver_iff_of_iso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsSmoothAffineCurveOver K ↔ X.IsSmoothAffineCurveOver K := by
  have he : e.hom ≫ (X ↘ Spec (.of K)) = X' ↘ Spec (.of K) := comp_over e.hom (Spec (.of K))
  have hinv : e.inv ≫ (X' ↘ Spec (.of K)) = X ↘ Spec (.of K) := by
    rw [← he, Iso.inv_hom_id_assoc]
  rw [isSmoothAffineCurveOver_iff, isSmoothAffineCurveOver_iff, isAffineCurveOver_iff_of_iso K e]
  exact and_congr_right fun _ ↦
    ⟨fun _ ↦ by rw [← hinv]; infer_instance, fun _ ↦ by rw [← he]; infer_instance⟩
/-- Coordinate-ring characterization: `Spec (.of A)` is an affine curve over `K` iff `A` is a
finitely generated `K`-domain with `Algebra.trdeg K A = 1`. -/
theorem isAffineCurveOver_spec_iff (K : Type u) [Field K] (A : Type u) [CommRing A]
    [Algebra K A] : (Spec (.of A)).IsAffineCurveOver K ↔
      IsDomain A ∧ Algebra.FiniteType K A ∧ Algebra.trdeg K A = 1 := by
  have htr_eq : ∀ [IsDomain A] [IsIntegral (Spec (.of A))],
      Algebra.trdeg K A = Algebra.trdeg K (Spec (.of A)).functionField := fun {_ _} ↦ by
    obtain ⟨e⟩ := Hom.nonempty_functionField_algEquiv_of_isOpenImmersion
      (k := K) (R := A) (Y := Spec (.of A)) (𝟙 _) (by simp [specOverSpec_over]) (FractionRing A)
    rw [e.trdeg_eq, ← trdeg_add_eq K A (A := FractionRing A),
      trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic (FractionRing A) A⁰), add_zero]
  refine ⟨fun h ↦ ?_, fun ⟨hdom, hft, htr⟩ ↦ ?_⟩
  · obtain ⟨hdom, hft⟩ := (isAffineVarietyOver_spec_iff K A).mp h.toIsAffineVarietyOver
    let _ := hdom; let _ := hft; have : IsIntegral (Spec (.of A)) := h.toIsIntegral
    rw [htr_eq, ← cast_varietyDim_eq_trdeg_functionField K, h.varietyDim_eq_one, Nat.cast_one]
    exact ⟨hdom, hft, rfl⟩
  · let _ := hdom; let _ := hft
    have hV : (Spec (.of A)).IsAffineVarietyOver K := instIsAffineVarietyOverSpec K A
    have : IsIntegral (Spec (.of A)) := hV.toIsIntegral
    exact ⟨by change (Spec (.of A)).varietyDim K = 1; rw [varietyDim_def, ← htr_eq, htr]; simp⟩
/-- For an affine curve `X` over `K`, `Γ(X, ⊤)` is an integral domain. -/
theorem IsAffineCurveOver.isDomain_top (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [hX : X.IsAffineCurveOver K] : IsDomain Γ(X, ⊤) := by
  have : IsIntegral X := hX.toIsIntegral; infer_instance
/-- For an affine curve `X` over `K`, `Γ(X, ⊤)` is a finitely generated `K`-algebra. -/
theorem IsAffineCurveOver.finiteType_top (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [hX : X.IsAffineCurveOver K] : Algebra.FiniteType K Γ(X, ⊤) := by
  have : IsAffine X := hX.toIsAffine
  exact ((isAffineCurveOver_spec_iff K Γ(X, ⊤)).mp
    ((isAffineCurveOver_iff_of_iso K (X.isoSpec : X ≅ Spec (.of Γ(X, ⊤)))).mp hX)).2.1
/-- For an affine curve `X` over `K`, `Γ(X, ⊤)` is a Noetherian ring. -/
theorem IsAffineCurveOver.isNoetherianRing_top (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [X.IsAffineCurveOver K] : IsNoetherianRing Γ(X, ⊤) :=
  have := IsAffineCurveOver.finiteType_top K (X := X)
  Algebra.FiniteType.isNoetherianRing K Γ(X, ⊤)
/-- For an affine curve `X` over `K`, `Γ(X, ⊤)` has transcendence degree `1` over `K`. -/
theorem IsAffineCurveOver.trdeg_top_eq_one (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [hX : X.IsAffineCurveOver K] : Algebra.trdeg K Γ(X, ⊤) = 1 := by
  have : IsAffine X := hX.toIsAffine
  exact ((isAffineCurveOver_spec_iff K Γ(X, ⊤)).mp
    ((isAffineCurveOver_iff_of_iso K (X.isoSpec : X ≅ Spec (.of Γ(X, ⊤)))).mp hX)).2.2
/-- For an affine curve `X` over `K`, `Γ(X, ⊤)` has Krull dimension `1`. -/
theorem IsAffineCurveOver.ringKrullDim_top_eq_one (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [hX : X.IsAffineCurveOver K] : ringKrullDim Γ(X, ⊤) = 1 := by
  have : IsIntegral X := hX.toIsIntegral; have : IsAffine X := hX.toIsAffine
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := hX.toLocallyOfFiniteType
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : Nonempty (Spec Γ(X, ⊤)) := Nonempty.map X.isoSpec.hom inferInstance
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  change topologicalKrullDim (Spec Γ(X, ⊤)) = 1
  rw [IsVarietyOver.topologicalKrullDim_eq_of_isOpenImmersion K X.isoSpec.inv,
    topologicalKrullDim_eq_varietyDim K, hX.varietyDim_eq_one, Nat.cast_one]
/-- For an affine curve `X` over `K`, `Γ(X, ⊤)` satisfies `Ring.DimensionLEOne`. -/
theorem IsAffineCurveOver.dimensionLEOne_top (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [X.IsAffineCurveOver K] : Ring.DimensionLEOne Γ(X, ⊤) := by
  have : IsDomain Γ(X, ⊤) := IsAffineCurveOver.isDomain_top K
  have hle : Ring.KrullDimLE 1 Γ(X, ⊤) := by
    rw [Ring.krullDimLE_iff, IsAffineCurveOver.ringKrullDim_top_eq_one K]; rfl
  exact ⟨fun hp hprime ↦ (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hle) _ hp hprime⟩
/-- The coordinate ring `Γ(X, ⊤)` of an affine curve `X` over `K` is not a field. -/
theorem IsAffineCurveOver.not_isField_top (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [X.IsAffineCurveOver K] : ¬ IsField Γ(X, ⊤) := fun hf ↦ by
  let _ : Field Γ(X, ⊤) := hf.toField
  have h0 : ringKrullDim Γ(X, ⊤) = 0 := ringKrullDim_eq_zero_of_field Γ(X, ⊤)
  rw [IsAffineCurveOver.ringKrullDim_top_eq_one K] at h0; exact one_ne_zero h0
/-- The coordinate ring `Γ(X, ⊤)` of an affine curve `X` over `K` is not finite-dimensional. -/
theorem IsAffineCurveOver.not_finiteDimensional_top (K : Type u) [Field K]
    [X.Over (Spec (.of K))] [X.IsAffineCurveOver K] : ¬ FiniteDimensional K Γ(X, ⊤) := fun _ ↦ by
  have h0 : Algebra.trdeg K Γ(X, ⊤) = 0 := trdeg_eq_zero_iff.mpr inferInstance
  rw [IsAffineCurveOver.trdeg_top_eq_one K] at h0; exact one_ne_zero h0
/-- Every smooth affine curve `X` over `K` is a regular scheme. -/
theorem IsSmoothAffineCurveOver.isRegular (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [X.IsSmoothAffineCurveOver K] : TauCeti.AlgebraicGeometry.IsRegular X :=
  IsSmoothVarietyOver.isRegular K
/-- Over a perfect field `K`, an affine curve `X` is smooth over `K` iff `X` is regular. -/
theorem isSmoothAffineCurveOver_iff_isRegular (K : Type u) [Field K] [PerfectField K]
    [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] :
    X.IsSmoothAffineCurveOver K ↔ TauCeti.AlgebraicGeometry.IsRegular X := by
  refine ⟨fun h ↦ @IsSmoothAffineCurveOver.isRegular X K _ _ h, fun hReg ↦ ?_⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := hX.toLocallyOfFiniteType
  have : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) := hReg.isRegularLocalRing_stalk
  have : Smooth (X ↘ Spec (.of K)) := Hom.smooth_of_isRegularLocalRing_stalk (X ↘ Spec (.of K))
  exact ⟨⟩
/-- For a regular affine curve `X` over `K`, `Γ(X, ⊤)` is a Dedekind domain. -/
theorem isDedekindDomain_of_isRegular_curve (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [hX : X.IsAffineCurveOver K] [TauCeti.AlgebraicGeometry.IsRegular X] :
    IsDedekindDomain Γ(X, ⊤) := by
  have : IsDomain Γ(X, ⊤) := IsAffineCurveOver.isDomain_top K
  have : IsAffine X := hX.toIsAffine
  have : IsNoetherianRing Γ(X, ⊤) := IsAffineCurveOver.isNoetherianRing_top K
  have : Ring.DimensionLEOne Γ(X, ⊤) := IsAffineCurveOver.dimensionLEOne_top K
  have : IsIntegrallyClosed Γ(X, ⊤) :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.isIntegrallyClosed_of_isAffineOpen
      (isAffineOpen_top X)
  exact (isDedekindDomain_iff Γ(X, ⊤) (FractionRing Γ(X, ⊤))).mpr ⟨inferInstance, inferInstance,
    inferInstance, fun hx ↦ (isIntegrallyClosed_iff (FractionRing Γ(X, ⊤))).mp inferInstance hx⟩
/-- An affine curve `X` over `K` is regular iff `Γ(X, ⊤)` is a Dedekind domain. -/
theorem isRegular_iff_isDedekindDomain_of_isAffineCurveOver (K : Type u) [Field K]
    [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] :
    TauCeti.AlgebraicGeometry.IsRegular X ↔ IsDedekindDomain Γ(X, ⊤) := by
  refine ⟨fun _ ↦ isDedekindDomain_of_isRegular_curve K, fun _ ↦ ?_⟩
  have : IsIntegral X := hX.toIsIntegral; have : IsAffine X := hX.toIsAffine
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := hX.toLocallyOfFiniteType
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : IsNoetherian X := IsVarietyOver.isNoetherian K
  have htop : topologicalKrullDim X ≤ 1 := by
    rw [topologicalKrullDim_eq_varietyDim K, hX.varietyDim_eq_one, Nat.cast_one]
  have : TauCeti.AlgebraicGeometry.IsNormalScheme X :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion X.isoSpec.hom
  exact TauCeti.AlgebraicGeometry.IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one htop
/-- The affine line `Spec (.of (Polynomial K))` is an affine curve over `K`. -/
instance instIsAffineCurveOverSpecPolynomial (K : Type u) [Field K] :
    (Spec (.of (Polynomial K))).IsAffineCurveOver K := ⟨varietyDim_spec_polynomial K⟩
/-- The affine line `Spec (.of (Polynomial K))` is a smooth affine curve over `K`. -/
instance instIsSmoothAffineCurveOverSpecPolynomial (K : Type u) [Field K] :
    (Spec (.of (Polynomial K))).IsSmoothAffineCurveOver K :=
  have : Smooth (Spec (.of (Polynomial K)) ↘ Spec (.of K)) :=
    (instIsSmoothVarietyOverSpecPolynomial K).toSmooth
  ⟨⟩
/-- Every affine curve `X` over `K` admits a dominant `K`-morphism to
`Spec (.of (Polynomial K))`. -/
theorem IsAffineCurveOver.exists_dominant_to_affineLine (K : Type u) [Field K]
    [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] :
    ∃ π : X ⟶ Spec (.of (Polynomial K)), Hom.IsOver π (Spec (.of K)) ∧ IsDominant π := by
  have : IsIntegral X := hX.toIsIntegral; have : IsAffine X := hX.toIsAffine
  have : IsDomain Γ(X, ⊤) := IsAffineCurveOver.isDomain_top K
  have hnot_alg : ¬ Algebra.IsAlgebraic K Γ(X, ⊤) := fun halg ↦ by
    have h0 : Algebra.trdeg K Γ(X, ⊤) = 0 := trdeg_eq_zero_iff.mpr halg
    rw [IsAffineCurveOver.trdeg_top_eq_one K] at h0; exact one_ne_zero h0
  rw [Algebra.isAlgebraic_def, not_forall] at hnot_alg
  obtain ⟨t, ht⟩ := hnot_alg
  let φ : Polynomial K →ₐ[K] Γ(X, ⊤) := Polynomial.aeval t
  let ψ : Spec Γ(X, ⊤) ⟶ Spec (.of (Polynomial K)) := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have : IsDominant ψ :=
    isDominant_specMap_of_injective _ ((transcendental_iff_injective (R := K) (x := t)).mp ht)
  have : IsIntegral (Spec Γ(X, ⊤)) := (affine_isIntegral_iff Γ(X, ⊤)).mpr inferInstance
  let π : X ⟶ Spec (.of (Polynomial K)) :=
    (X.isoSpec.hom : X ⟶ Spec (.of Γ(X, ⊤))) ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)
  refine ⟨π, ⟨?_⟩, ?_⟩
  · dsimp [π]
    rw [Category.assoc, specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      φ.comp_algebraMap, ← specOverSpec_over]
    exact toSpecΓ_comp_over K X
  · rw [isDominant_iff_genericPoint_eq]
    change ψ (X.isoSpec.hom (genericPoint X)) = _
    rw [X.isoSpec.hom.genericPoint_eq_of_isDominant, ψ.genericPoint_eq_of_isDominant]
end AffineCurves
/-! ### Closed points, maximal ideals, and local DVR subalgebras in `FractionRing Γ(X, ⊤)` -/
section ClosedPointsAndStalkSubalgebras
/-- Prime ideal of global functions `Γ(X, ⊤)` vanishing at `x`, i.e. `ker (X.Γevaluation x)`. -/
noncomputable def closedPointIdeal (X : Scheme.{u}) (x : X) : Ideal Γ(X, ⊤) :=
  RingHom.ker (X.Γevaluation x).hom
/-- Definitional formula for `AlgebraicGeometry.Scheme.closedPointIdeal`. -/
theorem closedPointIdeal_def (X : Scheme.{u}) (x : X) :
    X.closedPointIdeal x = RingHom.ker (X.Γevaluation x).hom := by rfl
/-- `f ∈ X.closedPointIdeal x` if and only if `X.Γevaluation x f = 0`. -/
@[simp, grind =] theorem mem_closedPointIdeal_iff {X : Scheme.{u}} {x : X} {f : Γ(X, ⊤)} :
    f ∈ X.closedPointIdeal x ↔ X.Γevaluation x f = 0 := by rfl
/-- For every point `x : X`, `X.closedPointIdeal x` is a prime ideal of `Γ(X, ⊤)`. -/
instance isPrime_closedPointIdeal (X : Scheme.{u}) (x : X) : (X.closedPointIdeal x).IsPrime :=
  RingHom.ker_isPrime (X.Γevaluation x).hom
/-- Pullback of `closedPointIdeal` along `f : X ⟶ Y` equals contraction along `f.appTop.hom`. -/
theorem closedPointIdeal_map {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    Y.closedPointIdeal (f x) = Ideal.comap f.appTop.hom (X.closedPointIdeal x) := by
  ext a; rw [Ideal.mem_comap, mem_closedPointIdeal_iff, mem_closedPointIdeal_iff,
    ← Γevaluation_naturality_apply f x a]
  exact (map_eq_zero_iff (f.residueFieldMap x).hom (f.residueFieldMap x).hom.injective).symm
/-- `(Spec R).closedPointIdeal p` pulls back along `(ΓSpecIso R).inv` to `p.asIdeal`. -/
theorem comap_ΓSpecIso_inv_closedPointIdeal (R : CommRingCat.{u}) (p : Spec R) :
    Ideal.comap (Scheme.ΓSpecIso R).inv.hom ((Spec R).closedPointIdeal p) = p.asIdeal := by
  have := p.isPrime; ext r; rw [Ideal.mem_comap, mem_closedPointIdeal_iff]
  have halg : CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField) ≫
      (Spec.residueFieldIso R p).inv = (Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation p :=
    (Spec.algebraMap_residueFieldIso_inv R p).trans
      (congrArg ((Scheme.ΓSpecIso R).inv ≫ ·) ((Spec R).germ_residue (U := ⊤) p trivial))
  have happ := congr($halg r); rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at happ
  rw [← happ, map_eq_zero_iff _ (Spec.residueFieldIso R p).inv.hom.injective]
  change algebraMap R p.asIdeal.ResidueField r = 0 ↔ r ∈ p.asIdeal
  rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
/-- For every scheme `X` and `x : X`, `(X.toSpecΓ x).asIdeal = X.closedPointIdeal x`. -/
theorem asIdeal_toSpecΓ_eq_closedPointIdeal (X : Scheme.{u}) (x : X) :
    (X.toSpecΓ x).asIdeal = X.closedPointIdeal x := by
  rw [← comap_ΓSpecIso_inv_closedPointIdeal Γ(X, ⊤) (X.toSpecΓ x),
    closedPointIdeal_map X.toSpecΓ x, Ideal.comap_comap]
  have hid : X.toSpecΓ.appTop.hom.comp (Scheme.ΓSpecIso Γ(X, ⊤)).inv.hom = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, CommRingCat.hom_id]
  rw [hid, Ideal.comap_id]
/-- On an affine scheme `X`, `X.closedPointIdeal` is injective on points. -/
theorem closedPointIdeal_injective (X : Scheme.{u}) [IsAffine X] :
    Function.Injective X.closedPointIdeal := fun x₁ x₂ h ↦ by
  have hp : X.isoSpec.hom x₁ = X.isoSpec.hom x₂ := PrimeSpectrum.ext <| by
    change (X.toSpecΓ x₁).asIdeal = (X.toSpecΓ x₂).asIdeal
    rw [asIdeal_toSpecΓ_eq_closedPointIdeal, asIdeal_toSpecΓ_eq_closedPointIdeal, h]
  simpa [← Scheme.Hom.comp_apply] using congrArg X.isoSpec.inv hp
/-- On an affine scheme `X`, `{x}` is closed iff `(X.closedPointIdeal x).IsMaximal`. -/
theorem isClosed_singleton_iff_isMaximal_closedPointIdeal (X : Scheme.{u}) [IsAffine X]
    {x : X} : IsClosed ({x} : Set X) ↔ (X.closedPointIdeal x).IsMaximal := by
  refine ((TopCat.homeoOfIso (Scheme.forgetToTop.mapIso X.isoSpec)).isClosed_image
    (s := {x})).symm.trans ?_
  rw [Set.image_singleton]
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal (X.toSpecΓ x)).trans
    (by rw [asIdeal_toSpecΓ_eq_closedPointIdeal])
/-- At a closed point `x` of an affine curve `X` over `K`, `X.closedPointIdeal x` is maximal. -/
theorem isMaximal_closedPointIdeal (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] {x : X}
    (hx : IsClosed ({x} : Set X)) : (X.closedPointIdeal x).IsMaximal :=
  have : IsAffine X := hX.toIsAffine
  (isClosed_singleton_iff_isMaximal_closedPointIdeal X).mp hx
/-- At a closed point `x` of an affine curve `X` over `K`, `X.closedPointIdeal x` is nonzero. -/
theorem closedPointIdeal_ne_bot (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] {x : X}
    (hx : IsClosed ({x} : Set X)) : X.closedPointIdeal x ≠ ⊥ := fun hbot ↦ by
  have : (⊥ : Ideal Γ(X, ⊤)).IsMaximal := hbot ▸ isMaximal_closedPointIdeal K hx
  let _ : Field (Γ(X, ⊤) ⧸ (⊥ : Ideal Γ(X, ⊤))) := Ideal.Quotient.field _
  exact IsAffineCurveOver.not_isField_top K
    ((RingEquiv.quotientBot Γ(X, ⊤)).symm.toMulEquiv.isField (Field.toIsField _))
/-- Every maximal ideal `m` of `Γ(X, ⊤)` on affine `X` equals `X.closedPointIdeal x` uniquely. -/
theorem existsUnique_isClosed_closedPointIdeal_eq (X : Scheme.{u}) [IsAffine X]
    (m : Ideal Γ(X, ⊤)) [hm : m.IsMaximal] :
    ∃! x : X, IsClosed ({x} : Set X) ∧ X.closedPointIdeal x = m := by
  let p : Spec Γ(X, ⊤) := ⟨m, hm.isPrime⟩; let x : X := X.isoSpec.inv p
  have hpx : X.toSpecΓ x = p := by
    change X.isoSpec.hom (X.isoSpec.inv p) = p
    rw [← Scheme.Hom.comp_apply, X.isoSpec.inv_hom_id]; rfl
  have hideal : X.closedPointIdeal x = m := by rw [← asIdeal_toSpecΓ_eq_closedPointIdeal, hpx]
  exact ⟨x, ⟨(isClosed_singleton_iff_isMaximal_closedPointIdeal X).mpr (hideal ▸ hm), hideal⟩,
    fun y ⟨_, hy⟩ ↦ closedPointIdeal_injective X (hy.trans hideal.symm)⟩
/-- The local subalgebra $A_x \subseteq \mathrm{FractionRing}\,\Gamma(X, \top)$ of global rational
functions regular at `x : X`, localized at `(X.closedPointIdeal x).primeCompl`. -/
noncomputable def stalkSubalgebra (X : Scheme.{u}) [IsIntegral X] (x : X) :
    Subalgebra Γ(X, ⊤) (FractionRing Γ(X, ⊤)) :=
  Localization.subalgebra.ofField (FractionRing Γ(X, ⊤)) (X.closedPointIdeal x).primeCompl
    (X.closedPointIdeal x).primeCompl_le_nonZeroDivisors
/-- `z ∈ X.stalkSubalgebra x` iff `z = f / g` for `f, g` with `X.Γevaluation x g ≠ 0`. -/
@[simp, grind =] theorem mem_stalkSubalgebra_iff {X : Scheme.{u}} [IsIntegral X] {x : X}
    {z : FractionRing Γ(X, ⊤)} : z ∈ X.stalkSubalgebra x ↔
      ∃ f g : Γ(X, ⊤), X.Γevaluation x g ≠ 0 ∧
        z = algebraMap Γ(X, ⊤) (FractionRing Γ(X, ⊤)) f /
          algebraMap Γ(X, ⊤) (FractionRing Γ(X, ⊤)) g := by
  change (∃ (f g : Γ(X, ⊤)) (_ : g ∈ (X.closedPointIdeal x).primeCompl),
      z = algebraMap Γ(X, ⊤) (FractionRing Γ(X, ⊤)) f *
        (algebraMap Γ(X, ⊤) (FractionRing Γ(X, ⊤)) g)⁻¹) ↔ _
  refine ⟨fun ⟨f, g, hg, hz⟩ ↦ ⟨f, g, ?_, hz.trans (div_eq_mul_inv _ _).symm⟩,
    fun ⟨f, g, hg, hz⟩ ↦ ⟨f, g, ?_, hz.trans (div_eq_mul_inv _ _)⟩⟩ <;>
    simpa [Ideal.mem_primeCompl_iff] using hg
/-- `X.stalkSubalgebra x` is a localization of `Γ(X, ⊤)` at `X.closedPointIdeal x`. -/
instance isLocalizationAtPrime_stalkSubalgebra (X : Scheme.{u}) [IsIntegral X] (x : X) :
    IsLocalization.AtPrime (X.stalkSubalgebra x) (X.closedPointIdeal x) := by
  unfold stalkSubalgebra; infer_instance
/-- `X.stalkSubalgebra x` is a local ring. -/
instance isLocalRing_stalkSubalgebra (X : Scheme.{u}) [IsIntegral X] (x : X) :
    IsLocalRing (X.stalkSubalgebra x) :=
  IsLocalization.AtPrime.isLocalRing (X.stalkSubalgebra x) (X.closedPointIdeal x)
/-- `FractionRing Γ(X, ⊤)` is canonically the fraction ring of `X.stalkSubalgebra x`. -/
instance isFractionRing_stalkSubalgebra (X : Scheme.{u}) [IsIntegral X] (x : X) :
    IsFractionRing (X.stalkSubalgebra x) (FractionRing Γ(X, ⊤)) := by
  unfold stalkSubalgebra; infer_instance
/-- At any closed point `x` of regular affine curve `X`, `X.stalkSubalgebra x` is a DVR. -/
theorem isDiscreteValuationRing_stalkSubalgebra (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] [TauCeti.AlgebraicGeometry.IsRegular X]
    {x : X} (hx : IsClosed ({x} : Set X)) :
    have : IsIntegral X := hX.toIsIntegral
    IsDiscreteValuationRing (X.stalkSubalgebra x) := by
  let _ : IsIntegral X := hX.toIsIntegral
  have : IsDedekindDomain Γ(X, ⊤) := isDedekindDomain_of_isRegular_curve K
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (A := Γ(X, ⊤)) (closedPointIdeal_ne_bot K hx) (X.stalkSubalgebra x)
/-- Global intersection `⨅ x closed, X.stalkSubalgebra x = ⊥` over `Γ(X, ⊤)`. -/
theorem iInf_stalkSubalgebra_closedPoints_eq_bot (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] :
    have : IsIntegral X := hX.toIsIntegral
    (⨅ (x : X) (_ : IsClosed ({x} : Set X)), X.stalkSubalgebra x) = ⊥ := by
  let _ : IsIntegral X := hX.toIsIntegral; have : IsAffine X := hX.toIsAffine
  refine le_antisymm (fun z hz ↦ ?_) bot_le
  let J : Ideal Γ(X, ⊤) :=
    { carrier := {g : Γ(X, ⊤) | ∃ f : Γ(X, ⊤),
        z * algebraMap Γ(X, ⊤) (FractionRing Γ(X, ⊤)) g =
          algebraMap Γ(X, ⊤) (FractionRing Γ(X, ⊤)) f}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦
        ⟨f₁ + f₂, by rw [map_add, mul_add, hf₁, hf₂, map_add]⟩
      smul_mem' := fun c {_} ⟨f, hf⟩ ↦
        ⟨c * f, by simp only [smul_eq_mul, map_mul]; rw [mul_left_comm, hf]⟩ }
  have hJtop : J = ⊤ := by
    by_contra hJne; obtain ⟨m, _, hJm⟩ := J.exists_le_maximal hJne
    obtain ⟨x, ⟨hx, hxm⟩, -⟩ := existsUnique_isClosed_closedPointIdeal_eq X m
    have hle : (⨅ (y : X) (_ : IsClosed ({y} : Set X)), X.stalkSubalgebra y) ≤
        X.stalkSubalgebra x := iInf₂_le x hx
    obtain ⟨f, g, hg0, hzg⟩ := mem_stalkSubalgebra_iff.mp (hle hz)
    have hmap_ne : algebraMap Γ(X, ⊤) (FractionRing Γ(X, ⊤)) g ≠ 0 := fun h0 ↦ hg0 <| by
      have := IsFractionRing.injective Γ(X, ⊤) (FractionRing Γ(X, ⊤))
        (h0.trans (map_zero _).symm)
      simp [this]
    have hgJ : g ∈ J := ⟨f, by rw [hzg, div_mul_cancel₀ _ hmap_ne]⟩
    exact hg0 (mem_closedPointIdeal_iff.mp (hxm ▸ hJm hgJ))
  obtain ⟨f, hf⟩ := (hJtop ▸ Submodule.mem_top : (1 : Γ(X, ⊤)) ∈ J)
  exact Algebra.mem_bot.mpr ⟨f, by simpa using hf.symm⟩
end ClosedPointsAndStalkSubalgebras
/-! ### Dominant morphisms, local DVR extensions, ramification index, and branch finiteness -/
namespace Hom
section DominantAndRamification
/-- Along a dominant morphism `π : X ⟶ Y` of integral schemes, `π.appTop.hom` is injective. -/
theorem appTop_injective_of_isDominant {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) [IsDominant π] : Function.Injective π.appTop.hom := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have heq : π.appTop = π.appLE ⊤ ⊤ le_rfl := π.app_eq_appLE
  change Function.Injective π.appTop; rw [heq]; exact π.appLE_injective_of_isDominant ⊤ ⊤ le_rfl
/-- Any `K`-morphism `π : X ⟶ Y` from locally of finite type to separated over `Spec (.of K)`
maps closed points of `X` to closed points of `Y`. -/
theorem isClosed_singleton_map_of_isDominant (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [IsSeparated (Y ↘ Spec (.of K))]
    (π : X ⟶ Y) [Hom.IsOver π (Spec (.of K))] {x : X}
    (hx : IsClosed ({x} : Set X)) : IsClosed ({π x} : Set Y) := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  have : IsFinite (X.fromSpecResidueField x ≫ (X ↘ Spec (.of K))) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have : IsFinite ((X.fromSpecResidueField x ≫ π) ≫ (Y ↘ Spec (.of K))) := by
    rwa [Category.assoc, comp_over π (Spec (.of K))]
  have : IsFinite (X.fromSpecResidueField x ≫ π) :=
    IsFinite.of_comp (X.fromSpecResidueField x ≫ π) (Y ↘ Spec (.of K))
  have hrng : Set.range (X.fromSpecResidueField x ≫ π) = {π x} := by
    change Set.range (π ∘ X.fromSpecResidueField x) = {π x}
    rw [Set.range_comp, X.range_fromSpecResidueField x, Set.image_singleton]
  rw [← hrng]; exact (X.fromSpecResidueField x ≫ π).isClosedMap.isClosed_range
/-- Nonzerodivisors of `Γ(Y, ⊤)` map into nonzerodivisors of `Γ(X, ⊤)` under dominant `π`. -/
theorem nonZeroDivisors_le_comap_appTop {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) [IsDominant π] : (Γ(Y, ⊤))⁰ ≤ (Γ(X, ⊤))⁰.comap π.appTop.hom := fun _ hg ↦
  Submonoid.mem_comap.mpr <| mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
    mem_nonZeroDivisors_iff_ne_zero.mp hg
      (π.appTop_injective_of_isDominant (h0.trans (map_zero _).symm))
/-- Ring homomorphism `FractionRing Γ(Y, ⊤) →+* FractionRing Γ(X, ⊤)` induced by dominant `π`. -/
noncomputable def fractionRingMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) [IsDominant π] : FractionRing Γ(Y, ⊤) →+* FractionRing Γ(X, ⊤) :=
  IsLocalization.map (FractionRing Γ(X, ⊤)) π.appTop.hom π.nonZeroDivisors_le_comap_appTop
/-- `π.fractionRingMap` commutes with `algebraMap` on global sections. -/
@[simp] theorem fractionRingMap_algebraMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) [IsDominant π] (g : Γ(Y, ⊤)) :
    π.fractionRingMap (algebraMap Γ(Y, ⊤) (FractionRing Γ(Y, ⊤)) g) =
      algebraMap Γ(X, ⊤) (FractionRing Γ(X, ⊤)) (π.appTop g) :=
  IsLocalization.map_eq π.nonZeroDivisors_le_comap_appTop g
/-- `π.fractionRingMap` is injective as a ring homomorphism between fraction fields. -/
theorem fractionRingMap_injective {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) [IsDominant π] : Function.Injective π.fractionRingMap :=
  π.fractionRingMap.injective
/-- `K`-algebra homomorphism `FractionRing Γ(Y, ⊤) →ₐ[K] FractionRing Γ(X, ⊤)` induced by `π`. -/
noncomputable def fractionRingAlgHom (K : Type u) [CommRing K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) [Hom.IsOver π (Spec (.of K))] [IsDominant π] :
    FractionRing Γ(Y, ⊤) →ₐ[K] FractionRing Γ(X, ⊤) where
  __ := π.fractionRingMap
  commutes' c := by
    change π.fractionRingMap (algebraMap K (FractionRing Γ(Y, ⊤)) c) =
      algebraMap K (FractionRing Γ(X, ⊤)) c
    rw [IsScalarTower.algebraMap_apply K Γ(Y, ⊤) (FractionRing Γ(Y, ⊤)),
      IsScalarTower.algebraMap_apply K Γ(X, ⊤) (FractionRing Γ(X, ⊤)),
      fractionRingMap_algebraMap]
    exact congrArg (algebraMap Γ(X, ⊤) (FractionRing Γ(X,
      ⊤))) ((π.appTopAlgHomAffineCurve K).commutes c)
/-- Evaluating `π.fractionRingAlgHom K` applies `π.fractionRingMap`. -/
@[simp] theorem fractionRingAlgHom_apply (K : Type u) [CommRing K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) [Hom.IsOver π (Spec (.of K))] [IsDominant π] (z : FractionRing Γ(Y, ⊤)) :
    π.fractionRingAlgHom K z = π.fractionRingMap z := by rfl
/-- `Algebra (FractionRing Γ(Y, ⊤)) (FractionRing Γ(X, ⊤))` structure induced by `π`. -/
@[instance_reducible] noncomputable def fractionRingAlgebra {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (π : X ⟶ Y) [IsDominant π] :
    Algebra (FractionRing Γ(Y, ⊤)) (FractionRing Γ(X, ⊤)) := π.fractionRingMap.toAlgebra
/-- Equipped with `π.fractionRingAlgebra`, `FractionRing Γ(X, ⊤)` is finite-dimensional over
`FractionRing Γ(Y, ⊤)` for any dominant `K`-morphism `π : X ⟶ Y` of affine curves. -/
theorem finiteDimensional_fractionRing (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : IsAffineCurveOver (X := X) K] [hY : IsAffineCurveOver (X := Y) K]
    (π : X ⟶ Y) [Hom.IsOver π (Spec (.of K))] [IsDominant π] :
    have : IsIntegral X := hX.toIsIntegral; have : IsIntegral Y := hY.toIsIntegral
    let _ := π.fractionRingAlgebra
    FiniteDimensional (FractionRing Γ(Y, ⊤)) (FractionRing Γ(X, ⊤)) := by
  let _ : IsIntegral X := hX.toIsIntegral; let _ : IsIntegral Y := hY.toIsIntegral
  let _ : Algebra (FractionRing Γ(Y, ⊤)) (FractionRing Γ(X, ⊤)) := π.fractionRingAlgebra
  have : IsScalarTower K (FractionRing Γ(Y, ⊤)) (FractionRing Γ(X, ⊤)) :=
    IsScalarTower.of_algebraMap_eq' (π.fractionRingAlgHom K).comp_algebraMap.symm
  let LX := FractionRing Γ(X, ⊤); let LY := FractionRing Γ(Y, ⊤)
  have htrX : Algebra.trdeg K LX = 1 := by
    rw [← trdeg_add_eq K Γ(X, ⊤) (A := LX),
      trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic LX (Γ(X, ⊤))⁰),
      add_zero, IsAffineCurveOver.trdeg_top_eq_one K]
  have htrY : Algebra.trdeg K LY = 1 := by
    rw [← trdeg_add_eq K Γ(Y, ⊤) (A := LY),
      trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic LY (Γ(Y, ⊤))⁰),
      add_zero, IsAffineCurveOver.trdeg_top_eq_one K]
  have hsum : Algebra.trdeg K LY + Algebra.trdeg LY LX = Algebra.trdeg K LX :=
    trdeg_add_eq K LY (A := LX)
  rw [htrY, htrX] at hsum
  have hlt : Algebra.trdeg LY LX < Cardinal.aleph0 :=
    le_add_self.trans_lt (hsum.trans_lt Cardinal.one_lt_aleph0)
  have hnat : 1 + Cardinal.toNat (Algebra.trdeg LY LX) = 1 :=
    Nat.cast_inj (R := Cardinal).mp (by push_cast; rwa [Cardinal.cast_toNat_of_lt_aleph0 hlt])
  have htr0 : Algebra.trdeg LY LX = 0 := by
    have h0 : Cardinal.toNat (Algebra.trdeg LY LX) = 0 := by omega
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hlt, h0, Nat.cast_zero]
  have : Algebra.IsAlgebraic LY LX := trdeg_eq_zero_iff.mp htr0
  have : Algebra.FiniteType K Γ(X, ⊤) := IsAffineCurveOver.finiteType_top K
  have : Algebra.EssFiniteType K LX := Algebra.EssFiniteType.comp K Γ(X, ⊤) LX
  have : Algebra.EssFiniteType LY LX := Algebra.EssFiniteType.of_comp K LY LX
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
/-- Along a dominant `K`-morphism `π : X ⟶ Y` of affine curves, `FractionRing Γ(X, ⊤)` is
finite-dimensional over `(π.fractionRingAlgHom K).fieldRange`. -/
theorem finiteDimensional_fractionRing_fieldRange (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : IsAffineCurveOver (X := X) K] [hY : IsAffineCurveOver (X := Y) K]
    (π : X ⟶ Y) [Hom.IsOver π (Spec (.of K))] [IsDominant π] :
    have : IsIntegral X := hX.toIsIntegral; have : IsIntegral Y := hY.toIsIntegral
    FiniteDimensional (π.fractionRingAlgHom K).fieldRange (FractionRing Γ(X, ⊤)) := by
  let _ : IsIntegral X := hX.toIsIntegral; let _ : IsIntegral Y := hY.toIsIntegral
  let _ := π.fractionRingAlgebra; have := π.finiteDimensional_fractionRing K
  refine Module.Finite.of_equiv_equiv (π.fractionRingAlgHom K).equivFieldRange.toRingEquiv
    (RingEquiv.refl _) ?_
  ext z; exact AlgHom.equivFieldRange_apply_coe (π.fractionRingAlgHom K) z
/-- Induced local ring homomorphism `Y.stalkSubalgebra (π x) →+* X.stalkSubalgebra x`. -/
noncomputable def stalkSubalgebraMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) [IsDominant π] (x : X) : Y.stalkSubalgebra (π x) →+* X.stalkSubalgebra x :=
  (π.fractionRingMap.comp (Y.stalkSubalgebra (π x)).val.toRingHom).codRestrict
    (X.stalkSubalgebra x).toSubring fun z ↦ by
      obtain ⟨f, g, hg, hz⟩ := mem_stalkSubalgebra_iff.mp z.2
      rw [Subalgebra.mem_toSubring, mem_stalkSubalgebra_iff]
      refine ⟨π.appTop f, π.appTop g, ?_, ?_⟩
      · rw [← Γevaluation_naturality_apply π x g]
        exact fun h0 ↦ hg ((map_eq_zero_iff _ (π.residueFieldMap x).hom.injective).mp h0)
      · change π.fractionRingMap z.1 = _
        rw [hz, map_div₀, fractionRingMap_algebraMap, fractionRingMap_algebraMap]
/-- Underlying fraction-field value of `π.stalkSubalgebraMap x z`. -/
@[simp] theorem coe_stalkSubalgebraMap_apply {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) [IsDominant π] (x : X) (z : Y.stalkSubalgebra (π x)) :
    ((π.stalkSubalgebraMap x z : X.stalkSubalgebra x) : FractionRing Γ(X, ⊤)) =
      π.fractionRingMap z.1 := by rfl
/-- `π.stalkSubalgebraMap x` commutes with `algebraMap` on global sections. -/
@[simp] theorem stalkSubalgebraMap_algebraMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) [IsDominant π] (x : X) (g : Γ(Y, ⊤)) :
    π.stalkSubalgebraMap x (algebraMap Γ(Y, ⊤) (Y.stalkSubalgebra (π x)) g) =
      algebraMap Γ(X, ⊤) (X.stalkSubalgebra x) (π.appTop g) :=
  Subtype.ext (fractionRingMap_algebraMap π g)
/-- `π.stalkSubalgebraMap x` is injective. -/
theorem stalkSubalgebraMap_injective {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) [IsDominant π] (x : X) : Function.Injective (π.stalkSubalgebraMap x) :=
  fun _ _ hab ↦
    Subtype.ext <| π.fractionRingMap_injective (by simpa using congrArg Subtype.val hab)
/-- `π.stalkSubalgebraMap x` is a local ring homomorphism. -/
instance isLocalHom_stalkSubalgebraMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) [IsDominant π] (x : X) : IsLocalHom (π.stalkSubalgebraMap x) where
  map_nonunit z hz := by
    obtain ⟨f, g, hg, hfg⟩ := mem_stalkSubalgebra_iff.mp z.2
    have hg_nmem : g ∉ Y.closedPointIdeal (π x) := by simpa using hg
    have hg_unit : IsUnit (algebraMap Γ(Y, ⊤) (Y.stalkSubalgebra (π x)) g) :=
      IsLocalization.map_units (Y.stalkSubalgebra (π x))
        (⟨g, hg_nmem⟩ : (Y.closedPointIdeal (π x)).primeCompl)
    have hzg : z * algebraMap Γ(Y, ⊤) (Y.stalkSubalgebra (π x)) g =
        algebraMap Γ(Y, ⊤) (Y.stalkSubalgebra (π x)) f := Subtype.ext <| by
      have hg0 : algebraMap Γ(Y, ⊤) (FractionRing Γ(Y, ⊤)) g ≠ 0 := fun h0 ↦ hg_nmem <| by
        have := IsFractionRing.injective Γ(Y, ⊤) (FractionRing Γ(Y, ⊤))
          (h0.trans (map_zero _).symm)
        simp [this]
      change z.1 * algebraMap Γ(Y, ⊤) (FractionRing Γ(Y, ⊤)) g = _
      rw [hfg, div_mul_cancel₀ _ hg0]; rfl
    have hpf_unit : IsUnit (algebraMap Γ(X, ⊤) (X.stalkSubalgebra x) (π.appTop f)) := by
      rw [← stalkSubalgebraMap_algebraMap, ← hzg, map_mul]; exact hz.mul (hg_unit.map _)
    have hf_nmem : f ∉ Y.closedPointIdeal (π x) := by
      rw [closedPointIdeal_map]
      exact (IsLocalization.AtPrime.isUnit_to_map_iff (X.stalkSubalgebra x)
        (X.closedPointIdeal x) (π.appTop f)).mp hpf_unit
    exact isUnit_of_mul_isUnit_left (hzg.symm ▸ IsLocalization.map_units
      (Y.stalkSubalgebra (π x)) (⟨f, hf_nmem⟩ : (Y.closedPointIdeal (π x)).primeCompl))
/-- The ramification index $e_x(\pi) \in \mathbb{N}$ of $\pi : X \to Y$ at $x \in X$, defined as
`(X.closedPointIdeal x).ramificationIdx Γ(Y, ⊤)` along `π.appTop.hom`. -/
noncomputable def curveRamificationIdx {X Y : Scheme.{u}} (π : X ⟶ Y) (x : X) : ℕ :=
  let _ : Algebra Γ(Y, ⊤) Γ(X, ⊤) := π.appTop.hom.toAlgebra
  (X.closedPointIdeal x).ramificationIdx Γ(Y, ⊤)
/-- Definitional formula for `Hom.curveRamificationIdx`. -/
theorem curveRamificationIdx_def {X Y : Scheme.{u}} (π : X ⟶ Y) (x : X) :
    let _ : Algebra Γ(Y, ⊤) Γ(X, ⊤) := π.appTop.hom.toAlgebra
    π.curveRamificationIdx x = (X.closedPointIdeal x).ramificationIdx Γ(Y, ⊤) := by rfl
/-- The identity morphism `𝟙 X` has ramification index `1` at every point. -/
@[simp] theorem curveRamificationIdx_id (X : Scheme.{u}) (x : X) :
    Hom.curveRamificationIdx (𝟙 X) x = 1 := by
  rw [curveRamificationIdx_def]
  have : Algebra.IsUnramifiedAt Γ(X, ⊤) (X.closedPointIdeal x) := inferInstance
  exact Ideal.ramificationIdx_eq_one (X.closedPointIdeal x) Γ(X, ⊤)
private theorem ramificationIdx_eq_of_stalk_pow {B D R : Type*} [CommRing B] [CommRing D]
    [Algebra B D] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (p : Ideal B)
    (q : Ideal D) [q.IsPrime] [q.LiesOver p] (f : B →+* R) {e : ℕ}
    (hf_pow : p.map f = IsLocalRing.maximalIdeal R ^ e) (eIso : Localization.AtPrime q ≃+* R)
    (heIso : ∀ b : B, eIso (algebraMap B (Localization.AtPrime q) b) = f b) :
    q.ramificationIdx B = e := by
  have : IsDomain (Localization.AtPrime q) := eIso.toMulEquiv.isDomain R
  have : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eIso.symm
  have halg : eIso.symm.toRingHom.comp f = algebraMap B (Localization.AtPrime q) :=
    RingHom.ext fun b ↦ eIso.symm_apply_eq.mpr (heIso b).symm
  have hmap_loc : p.map (algebraMap B (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ e := by
    rw [← halg, ← Ideal.map_map, hf_pow, Ideal.map_pow,
      IsLocalRing.map_maximalIdeal_of_surjective eIso.symm.toRingHom eIso.symm.surjective]
  exact Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow p q e hmap_loc
/-- DVR uniformiser characterization of `π.curveRamificationIdx x` at a closed point `x` of a
dominant `K`-morphism `π : X ⟶ Y` between regular affine curves. -/
theorem exists_unit_mul_pow_curveRamificationIdx (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : IsAffineCurveOver (X := X) K] [hY : IsAffineCurveOver (X := Y) K]
    [TauCeti.AlgebraicGeometry.IsRegular X] [TauCeti.AlgebraicGeometry.IsRegular Y]
    (π : X ⟶ Y) [Hom.IsOver π (Spec (.of K))] [IsDominant π] {x : X}
    (hx : IsClosed ({x} : Set X)) :
    have : IsIntegral X := hX.toIsIntegral; have : IsIntegral Y := hY.toIsIntegral
    ∀ {t : Y.stalkSubalgebra (π x)} (_ : Irreducible t)
      {s : X.stalkSubalgebra x} (_ : Irreducible s),
      1 ≤ π.curveRamificationIdx x ∧
        ∃ u : (X.stalkSubalgebra x)ˣ,
          π.stalkSubalgebraMap x t =
            (u : X.stalkSubalgebra x) * s ^ (π.curveRamificationIdx x) := by
  let _ : IsIntegral X := hX.toIsIntegral; let _ : IsIntegral Y := hY.toIsIntegral
  have hy : IsClosed ({π x} : Set Y) := π.isClosed_singleton_map_of_isDominant K hx
  have : IsDiscreteValuationRing (X.stalkSubalgebra x) :=
    isDiscreteValuationRing_stalkSubalgebra K hx
  have : IsDiscreteValuationRing (Y.stalkSubalgebra (π x)) :=
    isDiscreteValuationRing_stalkSubalgebra K hy
  dsimp only; intro t ht s hs
  have ht_ne : π.stalkSubalgebraMap x t ≠ 0 :=
    fun h0 ↦ ht.ne_zero (π.stalkSubalgebraMap_injective x (h0.trans (map_zero _).symm))
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht_ne hs
  have he_pos : 1 ≤ e := by
    by_contra he0; rcases Nat.eq_zero_of_not_pos he0 with rfl; rw [pow_zero, mul_one] at hu
    exact ht.not_isUnit (isUnit_of_map_unit (π.stalkSubalgebraMap x) t (hu ▸ u.isUnit))
  let _ : Algebra Γ(Y, ⊤) Γ(X, ⊤) := π.appTop.hom.toAlgebra
  let p := Y.closedPointIdeal (π x); let q := X.closedPointIdeal x
  have : q.LiesOver p := ⟨closedPointIdeal_map π x⟩
  let eLoc : Localization.AtPrime q ≃ₐ[Γ(X, ⊤)] X.stalkSubalgebra x :=
    IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (X.stalkSubalgebra x)
  have hcomp : (algebraMap Γ(X, ⊤) (X.stalkSubalgebra x)).comp π.appTop.hom =
      (π.stalkSubalgebraMap x).comp (algebraMap Γ(Y, ⊤) (Y.stalkSubalgebra (π x))) :=
    RingHom.ext fun b ↦ (stalkSubalgebraMap_algebraMap π x b).symm
  have hmap_stalk : p.map ((algebraMap Γ(X, ⊤) (X.stalkSubalgebra x)).comp π.appTop.hom) =
      IsLocalRing.maximalIdeal (X.stalkSubalgebra x) ^ e := by
    rw [hcomp, ← Ideal.map_map,
      IsLocalization.AtPrime.map_eq_maximalIdeal p (Y.stalkSubalgebra (π x)),
      ht.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, hu, hs.maximalIdeal_eq,
      Ideal.span_singleton_pow, Ideal.span_singleton_mul_left_unit u.isUnit]
  have he_idx : π.curveRamificationIdx x = e := by
    rw [curveRamificationIdx_def]
    exact ramificationIdx_eq_of_stalk_pow p q _ hmap_stalk eLoc.toRingEquiv
      fun b ↦ eLoc.commutes (π.appTop b)
  exact ⟨he_idx ▸ he_pos, u, he_idx ▸ hu⟩
/-- At any closed point `x` of dominant `π : X ⟶ Y` of regular affine curves,
`1 ≤ π.curveRamificationIdx x`. -/
theorem one_le_curveRamificationIdx (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : IsAffineCurveOver (X := X) K] [hY : IsAffineCurveOver (X := Y) K]
    [TauCeti.AlgebraicGeometry.IsRegular X] [TauCeti.AlgebraicGeometry.IsRegular Y]
    (π : X ⟶ Y) [Hom.IsOver π (Spec (.of K))] [IsDominant π] {x : X}
    (hx : IsClosed ({x} : Set X)) : 1 ≤ π.curveRamificationIdx x := by
  let _ : IsIntegral X := hX.toIsIntegral; let _ : IsIntegral Y := hY.toIsIntegral
  have : IsDiscreteValuationRing (X.stalkSubalgebra x) :=
    isDiscreteValuationRing_stalkSubalgebra K hx
  have : IsDiscreteValuationRing (Y.stalkSubalgebra (π x)) :=
    isDiscreteValuationRing_stalkSubalgebra K (π.isClosed_singleton_map_of_isDominant K hx)
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (Y.stalkSubalgebra (π x))
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible (X.stalkSubalgebra x)
  exact (π.exists_unit_mul_pow_curveRamificationIdx K hx ht hs).1
/-- Uniqueness of `π.curveRamificationIdx x` from `π.stalkSubalgebraMap x t = u * s ^ e`. -/
theorem curveRamificationIdx_eq_of_unit_mul_pow (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : IsAffineCurveOver (X := X) K] [hY : IsAffineCurveOver (X := Y) K]
    [TauCeti.AlgebraicGeometry.IsRegular X] [TauCeti.AlgebraicGeometry.IsRegular Y]
    (π : X ⟶ Y) [Hom.IsOver π (Spec (.of K))] [IsDominant π] {x : X}
    (hx : IsClosed ({x} : Set X)) :
    have : IsIntegral X := hX.toIsIntegral; have : IsIntegral Y := hY.toIsIntegral
    ∀ {t : Y.stalkSubalgebra (π x)} (_ : Irreducible t)
      {s : X.stalkSubalgebra x} (_ : Irreducible s) {u : (X.stalkSubalgebra x)ˣ} {e : ℕ},
      π.stalkSubalgebraMap x t = (u : X.stalkSubalgebra x) * s ^ e →
      π.curveRamificationIdx x = e := by
  let _ : IsIntegral X := hX.toIsIntegral; let _ : IsIntegral Y := hY.toIsIntegral
  have : IsDiscreteValuationRing (X.stalkSubalgebra x) :=
    isDiscreteValuationRing_stalkSubalgebra K hx
  dsimp only; intro t ht s hs u e heq
  obtain ⟨-, v, hv⟩ := π.exists_unit_mul_pow_curveRamificationIdx K hx ht hs
  exact IsDiscreteValuationRing.unit_mul_pow_congr_pow hs hs v u _ e (hv.symm.trans heq)

/-- The branch locus of `π : X ⟶ Y`, defined as the image of ramified closed points of `X`. -/
def curveBranchLocus {X Y : Scheme.{u}} (π : X ⟶ Y) : Set Y :=
  π '' {x : X | IsClosed ({x} : Set X) ∧ 1 < π.curveRamificationIdx x}
/-- Membership characterization for `Hom.curveBranchLocus`. -/
@[simp, grind =] theorem mem_curveBranchLocus_iff {X Y : Scheme.{u}} (π : X ⟶ Y) {y : Y} :
    y ∈ π.curveBranchLocus ↔
      ∃ x : X, (IsClosed ({x} : Set X) ∧ 1 < π.curveRamificationIdx x) ∧ π x = y := by rfl

private theorem dvr_subalgebra_eq_of_subset {D L : Type*} [CommRing D] [IsDedekindDomain D]
    [Field L] [Algebra D L] [IsFractionRing D L] (R : Subring L) [IsDiscreteValuationRing R]
    (hDR : ∀ d : D, algebraMap D L d ∈ R)
    (hp : Ideal.comap ((algebraMap D L).codRestrict R hDR) (IsLocalRing.maximalIdeal R) ≠ ⊥) :
    let p := Ideal.comap ((algebraMap D L).codRestrict R hDR) (IsLocalRing.maximalIdeal R)
    have : p.IsPrime := Ideal.comap_isPrime _ _
    (Localization.subalgebra.ofField L p.primeCompl p.primeCompl_le_nonZeroDivisors : Set L) =
      (R : Set L) := by
  let ι : D →+* R := (algebraMap D L).codRestrict R hDR
  let p : Ideal D := Ideal.comap ι (IsLocalRing.maximalIdeal R)
  have : p.IsPrime := Ideal.comap_isPrime _ _
  let Lp : Subalgebra D L :=
    Localization.subalgebra.ofField L p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hsub : (Lp : Set L) ⊆ (R : Set L) := fun z hz ↦ by
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj p.primeCompl (⟨z, hz⟩ : Lp)
    obtain ⟨us, hus⟩ : IsUnit (ι s) := IsLocalRing.notMem_maximalIdeal.mp s.2
    have hs0 : algebraMap D L s ≠ 0 := fun h0 ↦
      s.2 ((IsFractionRing.injective D L (h0.trans (map_zero _).symm)) ▸ p.zero_mem)
    have hmul : (((ι b * ↑us⁻¹ : R) : L)) * algebraMap D L s = z * algebraMap D L s := by
      calc (((ι b * ↑us⁻¹ : R) : L)) * algebraMap D L s
        _ = (ι b : L) * (((↑us⁻¹ * ι s : R) : L)) := by
          change ((ι b : L) * ((us⁻¹ : Rˣ) : L)) * (ι s : L) = _; rw [mul_assoc]; rfl
        _ = algebraMap D L b := by rw [← hus, Units.inv_mul]; simp [ι]
        _ = z * algebraMap D L s := (congrArg Subtype.val hbs).symm
    exact mul_right_cancel₀ hs0 hmul ▸ (ι b * ↑us⁻¹).2
  refine Set.Subset.antisymm hsub ?_
  have : IsDiscreteValuationRing Lp :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (A := D) hp Lp
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Lp
  have hϖ_max : (⟨ϖ.1, hsub ϖ.2⟩ : R) ∈ IsLocalRing.maximalIdeal R := by
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj p.primeCompl ϖ
    have hb_p : ι b ∈ IsLocalRing.maximalIdeal R := by
      change b ∈ p; by_contra hb_not
      exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left (hbs.symm ▸
        IsLocalization.map_units Lp (⟨b, hb_not⟩ : p.primeCompl)))
    have hprod : (⟨ϖ.1, hsub ϖ.2⟩ : R) * ι s = ι b :=
      Subtype.ext (by simpa [ι] using congrArg Subtype.val hbs)
    rw [← hprod] at hb_p
    exact ((IsLocalRing.maximalIdeal.isMaximal R).isPrime.mem_or_mem hb_p).resolve_right s.2
  intro z hz
  rcases eq_or_ne (⟨z, hz⟩ : R) 0 with h0 | hz0
  · have hz_eq : z = 0 := congrArg Subtype.val h0
    exact hz_eq ▸ Lp.zero_mem
  · have hzL : z ≠ 0 := fun h0 ↦ hz0 (Subtype.ext h0)
    obtain ⟨n, u, hzu⟩ :=
      IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (K := L) hϖ hzL
    by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have hval : z = (((u : Lp) * ϖ ^ k : Lp) : L) := by
        rw [hzu, zpow_natCast, Units.smul_def, Algebra.smul_def]; rfl
      exact hval ▸ ((u : Lp) * ϖ ^ k).2
    · obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero (lt_of_not_ge hn)
      have hϖ0 : (ϖ : L) ≠ 0 := fun h0 ↦ hϖ.ne_zero (Subtype.ext h0)
      have heq_r : (⟨z, hz⟩ : R) * (⟨ϖ.1, hsub ϖ.2⟩ : R) ^ (k + 1) =
          ⟨(u : Lp).1, hsub (u : Lp).2⟩ := Subtype.ext <| by
        change z * (ϖ : L) ^ (k + 1) = (u : Lp).1
        rw [hzu, Units.smul_def, Algebra.smul_def, zpow_negSucc]
        change (u : Lp).1 * ((ϖ : L) ^ (k + 1))⁻¹ * (ϖ : L) ^ (k + 1) = (u : Lp).1
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hϖ0), mul_one]
      have hunit_r : IsUnit (⟨(u : Lp).1, hsub (u : Lp).2⟩ : R) :=
        isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : Lpˣ).1.1, hsub (u⁻¹ : Lpˣ).1.2⟩,
          Subtype.ext (by
            change (u : Lp).1 * (u⁻¹ : Lpˣ).1.1 = 1; exact congrArg Subtype.val u.mul_inv)⟩
      have hmem : (⟨z, hz⟩ : R) * (⟨ϖ.1, hsub ϖ.2⟩ : R) ^ (k + 1) ∈ IsLocalRing.maximalIdeal R :=
        Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hϖ_max _ (Nat.succ_pos k))
      exact False.elim ((IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (Ideal.eq_top_of_isUnit_mem _ (heq_r ▸ hmem) hunit_r))

private theorem ramificationIdx_eq_one_of_unramified_iso {B C A : Type*} [CommRing B]
    [CommRing C] [Algebra B C] [Algebra.EssFiniteType B C] [CommRing A] [IsDedekindDomain A]
    [Algebra B A] (px : Ideal C) (q : Ideal A) [px.IsPrime] [q.IsPrime] (hq_ne : q ≠ ⊥)
    [px.LiesOver (q.under B)] [Algebra.IsUnramifiedAt B px]
    (eIso : Localization.AtPrime px ≃+* Localization.AtPrime q)
    (heIso : ∀ b : B, eIso (algebraMap B (Localization.AtPrime px) b) =
      algebraMap B (Localization.AtPrime q) b) : q.ramificationIdx B = 1 := by
  let p := q.under B; have : q.LiesOver p := ⟨rfl⟩
  let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime px) :=
    Localization.AtPrime.algebraOfLiesOver p px
  have : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime px) :=
    Algebra.EssFiniteType.of_comp B (Localization.AtPrime p) (Localization.AtPrime px)
  have hmap_px : p.map (algebraMap B (Localization.AtPrime px)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime px) := by
    rw [IsScalarTower.algebraMap_eq B (Localization.AtPrime p) (Localization.AtPrime px),
      ← Ideal.map_map, IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)]
    exact Algebra.FormallyUnramified.map_maximalIdeal
      (R := Localization.AtPrime p) (S := Localization.AtPrime px)
  have halg : eIso.toRingHom.comp (algebraMap B (Localization.AtPrime px)) =
      algebraMap B (Localization.AtPrime q) := RingHom.ext heIso
  have hmap_q : p.map (algebraMap B (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 1 := by
    rw [pow_one, ← halg, ← Ideal.map_map, hmap_px]
    exact IsLocalRing.map_maximalIdeal_of_surjective eIso.toRingHom eIso.surjective
  have : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (A := A) hq_ne _
  exact Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow p q 1 hmap_q

private theorem finite_ramifiedPrimes_of_isSeparable {B A : Type u} [CommRing B]
    [IsDedekindDomain B] [TauCeti.Ring.IsJapanese B] [CommRing A] [IsDedekindDomain A]
    [Algebra B A] [FaithfulSMul B A]
    (hfin :
      let _ := FractionRing.liftAlgebra B (FractionRing A)
      FiniteDimensional (FractionRing B) (FractionRing A) ∧
        Algebra.IsSeparable (FractionRing B) (FractionRing A)) :
    {q : PrimeSpectrum A | Ideal.comap (algebraMap B A) q.asIdeal ≠ ⊥ ∧
      1 < q.asIdeal.ramificationIdx B}.Finite := by
  let _ : Algebra (FractionRing B) (FractionRing A) := FractionRing.liftAlgebra B (FractionRing A)
  have : IsScalarTower B (FractionRing B) (FractionRing A) :=
    FractionRing.isScalarTower_liftAlgebra B (FractionRing A)
  obtain ⟨hfd, hsep⟩ := hfin; have : FiniteDimensional (FractionRing B) (FractionRing A) := hfd
  have : Algebra.FiniteType (FractionRing B) (FractionRing A) :=
    (RingHom.finiteType_algebraMap (A := FractionRing B) (B := FractionRing A)).mp
      (RingHom.Finite.finiteType (RingHom.finite_algebraMap.mpr hfd))
  let C : Subalgebra B (FractionRing A) := integralClosure B (FractionRing A)
  have : IsDedekindDomain C :=
    integralClosure.isDedekindDomain_fractionRing (A := B) (L := FractionRing A)
  have : Module.Finite B C :=
    TauCeti.Ring.IsJapanese.finite_integralClosure (R := B) (FractionRing B) (FractionRing A)
  have hinj_BC : Function.Injective (algebraMap B C) := fun _ _ h ↦
    FaithfulSMul.algebraMap_injective B (FractionRing A) (congrArg Subtype.val h)
  have : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective B C).mpr hinj_BC
  have : Module.IsTorsionFree B C := ⟨fun b hb _ _ hxy ↦ mul_left_cancel₀
    (fun h0 ↦ hb.ne_zero (hinj_BC (h0.trans (map_zero _).symm)))
    (by simpa [Algebra.smul_def] using hxy)⟩
  have : IsFractionRing C (FractionRing A) :=
    IsIntegralClosure.isFractionRing_of_finite_extension B (FractionRing B) (FractionRing A) C
  let _ : Algebra (FractionRing B) (FractionRing C) := FractionRing.liftAlgebra B (FractionRing C)
  have : IsScalarTower B (FractionRing B) (FractionRing C) :=
    FractionRing.isScalarTower_liftAlgebra B (FractionRing C)
  have : Algebra.IsSeparable (FractionRing B) (FractionRing C) := by
    let eFrac : FractionRing C ≃ₐ[C] FractionRing A := FractionRing.algEquiv C (FractionRing A)
    refine (Algebra.IsSeparable.iff_of_equiv_equiv (RingEquiv.refl _) eFrac.toRingEquiv
      ?_).mpr hsep
    apply IsLocalization.ringHom_ext B⁰; ext b; symm
    change eFrac (algebraMap (FractionRing B) (FractionRing C) (algebraMap B _ b)) =
      algebraMap (FractionRing B) (FractionRing A) (algebraMap B _ b)
    rw [← IsScalarTower.algebraMap_apply B (FractionRing B) (FractionRing C),
      IsScalarTower.algebraMap_apply B C (FractionRing C), eFrac.commutes,
      ← IsScalarTower.algebraMap_apply B C (FractionRing A),
      IsScalarTower.algebraMap_apply B (FractionRing B) (FractionRing A)]
  have hfin_compl : (Algebra.unramifiedLocus B C)ᶜ.Finite :=
    Algebra.finite_compl_unramifiedLocus B C
  have hq_ne : ∀ {q : PrimeSpectrum A},
      Ideal.comap (algebraMap B A) q.asIdeal ≠ ⊥ → q.asIdeal ≠ ⊥ := fun hp h0 ↦ hp <| by
    rw [h0]; ext b; simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun hb ↦ FaithfulSMul.algebraMap_injective B A (hb.trans (map_zero _).symm),
      fun hb ↦ hb ▸ map_zero _⟩
  let locA (q : PrimeSpectrum A) : Subalgebra A (FractionRing A) :=
    Localization.subalgebra.ofField (FractionRing A) q.asIdeal.primeCompl
      q.asIdeal.primeCompl_le_nonZeroDivisors
  have hLocal : ∀ q : PrimeSpectrum A, IsLocalRing (locA q) := fun q ↦ by
    have := q.isPrime; exact IsLocalization.AtPrime.isLocalRing (locA q) q.asIdeal
  have hC_mem : ∀ (q : PrimeSpectrum A), Ideal.comap (algebraMap B A) q.asIdeal ≠ ⊥ →
      ∀ c : C, algebraMap C (FractionRing A) c ∈ (locA q).toSubring := fun q hp c ↦ by
    have := q.isPrime; let _ := hLocal q
    have : IsDiscreteValuationRing (locA q) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (A := A) (hq_ne hp) _
    let _ : Algebra B (locA q) := ((algebraMap A (locA q)).comp (algebraMap B A)).toAlgebra
    have : IsScalarTower B (locA q) (FractionRing A) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp
      (inferInstance : IsIntegrallyClosed (locA q)) (IsIntegral.tower_top (R := B) c.2)
    change (c : FractionRing A) ∈ (locA q).toSubring
    have hcw : (w : FractionRing A) = (c : FractionRing A) := hw; rw [← hcw]; exact w.2
  let S_ram := {q : PrimeSpectrum A | Ideal.comap (algebraMap B A) q.asIdeal ≠ ⊥ ∧
    1 < q.asIdeal.ramificationIdx B}
  let toPrime : S_ram → PrimeSpectrum C := fun ⟨q, hp, _⟩ ↦
    let _ := hLocal q
    ⟨Ideal.comap ((algebraMap C (FractionRing A)).codRestrict (locA q).toSubring (hC_mem q hp))
      (IsLocalRing.maximalIdeal (locA q)), Ideal.comap_isPrime _ _⟩
  have hLp_eq : ∀ u : S_ram,
      let px := (toPrime u).asIdeal; have := (toPrime u).isPrime
      px.LiesOver (u.1.asIdeal.under B) ∧
        (Localization.subalgebra.ofField (FractionRing A) px.primeCompl
          px.primeCompl_le_nonZeroDivisors : Set (FractionRing A)) =
          (locA u.1 : Set (FractionRing A)) := by
    rintro ⟨q, hp, hram⟩
    have := q.isPrime; let _ := hLocal q
    have : IsDiscreteValuationRing (locA q) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (A := A) (hq_ne hp) _
    let pC := toPrime ⟨q, hp, hram⟩; let px := pC.asIdeal; have : px.IsPrime := pC.isPrime
    have hlies : px.LiesOver (q.asIdeal.under B) := ⟨by
      ext b; symm; rw [Ideal.mem_under, Ideal.mem_comap]
      change algebraMap A (locA q) (algebraMap B A b) ∈ IsLocalRing.maximalIdeal (locA q) ↔
        b ∈ q.asIdeal.under B
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (locA q) q.asIdeal, Ideal.mem_under]⟩
    have hpx_ne : px ≠ ⊥ := fun hbot ↦ hp <| by
      change q.asIdeal.under B = ⊥
      rw [hlies.over, hbot]; ext b; simp only [Ideal.mem_under, Ideal.mem_bot]
      exact ⟨fun hb ↦ hinj_BC (hb.trans (map_zero _).symm), fun hb ↦ hb ▸ map_zero _⟩
    exact ⟨hlies, dvr_subalgebra_eq_of_subset (locA q).toSubring (hC_mem q hp) hpx_ne⟩
  have : Algebra.FiniteType B C :=
    (RingHom.finiteType_algebraMap (A := B) (B := C)).mp
      (RingHom.Finite.finiteType (RingHom.finite_algebraMap.mpr inferInstance))
  have himg_ram : ∀ u : S_ram, toPrime u ∈ (Algebra.unramifiedLocus B C)ᶜ := by
    intro u hunram
    obtain ⟨hlies, hset⟩ := hLp_eq u; rcases u with ⟨q, hp, hram⟩
    have := q.isPrime; let _ := hLocal q; dsimp at hlies hset
    let pC := toPrime ⟨q, hp, hram⟩; let px := pC.asIdeal; have : px.IsPrime := pC.isPrime
    have : px.LiesOver (q.asIdeal.under B) := hlies; have : Algebra.IsUnramifiedAt B px := hunram
    let Lp : Subalgebra C (FractionRing A) :=
      Localization.subalgebra.ofField (FractionRing A) px.primeCompl
        px.primeCompl_le_nonZeroDivisors
    let eLocC : Localization.AtPrime px ≃ₐ[C] Lp :=
      IsLocalization.algEquiv px.primeCompl (Localization.AtPrime px) Lp
    let eSub : Lp ≃+* locA q :=
      { toFun := fun w ↦ ⟨w.1, (Set.ext_iff.mp hset w.1).mp w.2⟩
        invFun := fun w ↦ ⟨w.1, (Set.ext_iff.mp hset w.1).mpr w.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    let eLocA : Localization.AtPrime q.asIdeal ≃ₐ[A] locA q :=
      IsLocalization.algEquiv q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal) (locA q)
    have hidx1 : q.asIdeal.ramificationIdx B = 1 :=
      ramificationIdx_eq_one_of_unramified_iso px q.asIdeal (hq_ne hp)
        (eLocC.toRingEquiv.trans (eSub.trans eLocA.symm.toRingEquiv)) fun b ↦ by
          apply eLocA.injective; apply Subtype.ext
          change (eLocA (eLocA.symm (eSub (eLocC (algebraMap C (Localization.AtPrime px)
              (algebraMap B C b)))))).1 =
            (eLocA (algebraMap A (Localization.AtPrime q.asIdeal) (algebraMap B A b))).1
          rw [AlgEquiv.apply_symm_apply, eLocC.commutes, eLocA.commutes]; rfl
    exact absurd hidx1 (ne_of_gt hram)
  have hinj_prime : Function.Injective toPrime := fun u₁ u₂ h_eq ↦ by
    have hstalk_eq : (locA u₁.1 : Set (FractionRing A)) = (locA u₂.1 : Set (FractionRing A)) := by
      rw [← (hLp_eq u₁).2, ← (hLp_eq u₂).2]; congr 3
      exact congrArg PrimeSpectrum.asIdeal h_eq
    have hideal_le : ∀ (v₁ v₂ : S_ram),
        (locA v₁.1 : Set (FractionRing A)) ⊆ (locA v₂.1 : Set (FractionRing A)) →
        v₂.1.asIdeal ≤ v₁.1.asIdeal := fun v₁ v₂ hsub f hf_mem ↦ by
      have := v₁.1.isPrime; have := v₂.1.isPrime
      let _ := hLocal v₁.1; let _ := hLocal v₂.1
      by_contra hf_nmem
      obtain ⟨u_inv, hu_inv⟩ := IsLocalization.map_units (locA v₁.1)
        (⟨f, hf_nmem⟩ : v₁.1.asIdeal.primeCompl)
      have hmul_one : algebraMap A (FractionRing A) f *
          (u_inv⁻¹ : (locA v₁.1)ˣ).1.1 = 1 := by
        have hm := congrArg Subtype.val u_inv.mul_inv
        change (u_inv : locA v₁.1).1 * (u_inv⁻¹ : (locA v₁.1)ˣ).1.1 = 1 at hm
        rw [hu_inv] at hm; exact hm
      have hf_unit₂ : IsUnit (algebraMap A (locA v₂.1) f) :=
        isUnit_iff_exists_inv.mpr ⟨⟨_, hsub (u_inv⁻¹ : (locA v₁.1)ˣ).1.2⟩, Subtype.ext hmul_one⟩
      exact ((IsLocalization.AtPrime.isUnit_to_map_iff (locA v₂.1)
        v₂.1.asIdeal f).mp hf_unit₂) hf_mem
    exact Subtype.ext <| PrimeSpectrum.ext <|
      le_antisymm (hideal_le u₂ u₁ hstalk_eq.symm.subset) (hideal_le u₁ u₂ hstalk_eq.subset)
  have : Finite S_ram := @Finite.of_injective S_ram _ hfin_compl.to_subtype
    (fun u ↦ ⟨toPrime u, himg_ram u⟩) (fun _ _ h ↦ hinj_prime (congrArg Subtype.val h))
  exact Set.toFinite S_ram
/-- **Hartshorne Proposition IV.2.2(a) (separable form)**: for any dominant `K`-morphism
`π : X ⟶ Y` of regular affine curves over `K` with separable function-field extension, only
finitely many closed points of `X` ramify (`π` need not be finite). -/
theorem finite_ramifiedClosedPoints_of_isSeparable (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : IsAffineCurveOver (X := X) K] [hY : IsAffineCurveOver (X := Y) K]
    [TauCeti.AlgebraicGeometry.IsRegular X] [TauCeti.AlgebraicGeometry.IsRegular Y]
    (π : X ⟶ Y) [Hom.IsOver π (Spec (.of K))] [IsDominant π] (hsep :
      have : IsIntegral X := hX.toIsIntegral; have : IsIntegral Y := hY.toIsIntegral
      Algebra.IsSeparable (π.fractionRingAlgHom K).fieldRange (FractionRing Γ(X, ⊤))) :
    {x : X | IsClosed ({x} : Set X) ∧ 1 < π.curveRamificationIdx x}.Finite := by
  let _ : IsIntegral X := hX.toIsIntegral; let _ : IsIntegral Y := hY.toIsIntegral
  have : IsAffine X := hX.toIsAffine
  have : IsDedekindDomain Γ(Y, ⊤) := isDedekindDomain_of_isRegular_curve K (X := Y)
  have : IsDedekindDomain Γ(X, ⊤) := isDedekindDomain_of_isRegular_curve K (X := X)
  have : Algebra.FiniteType K Γ(Y, ⊤) := IsAffineCurveOver.finiteType_top K (X := Y)
  have : TauCeti.Ring.IsJapanese Γ(Y, ⊤) :=
    TauCeti.Ring.IsUniversallyJapanese.isJapanese (R := K) Γ(Y, ⊤)
  let _ : Algebra Γ(Y, ⊤) Γ(X, ⊤) := π.appTop.hom.toAlgebra
  have : FaithfulSMul Γ(Y, ⊤) Γ(X, ⊤) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr π.appTop_injective_of_isDominant
  let injY := FaithfulSMul.algebraMap_injective Γ(Y, ⊤) (FractionRing Γ(X, ⊤))
  have hring_eq : IsFractionRing.lift injY = π.fractionRingMap := by
    apply IsLocalization.ringHom_ext (Γ(Y, ⊤))⁰; ext b
    change IsFractionRing.lift injY (algebraMap Γ(Y, ⊤) (FractionRing Γ(Y, ⊤)) b) =
      π.fractionRingMap (algebraMap Γ(Y, ⊤) (FractionRing Γ(Y, ⊤)) b)
    rw [IsFractionRing.lift_algebraMap, fractionRingMap_algebraMap]; rfl
  have halg_eq :
      FractionRing.liftAlgebra Γ(Y, ⊤) (FractionRing Γ(X, ⊤)) = π.fractionRingAlgebra :=
    congrArg RingHom.toAlgebra hring_eq
  have hfinP := finite_ramifiedPrimes_of_isSeparable (B := Γ(Y, ⊤)) (A := Γ(X, ⊤)) <| by
    let liftAlg := FractionRing.liftAlgebra Γ(Y, ⊤) (FractionRing Γ(X, ⊤))
    change @FiniteDimensional _ _ _ _ liftAlg.toModule ∧ @Algebra.IsSeparable _ _ _ _ liftAlg
    rw [show liftAlg = π.fractionRingAlgebra from halg_eq]
    let _ := π.fractionRingAlgebra
    refine ⟨π.finiteDimensional_fractionRing K, (Algebra.IsSeparable.iff_of_equiv_equiv
      (π.fractionRingAlgHom K).equivFieldRange.toRingEquiv (RingEquiv.refl _) ?_).mpr hsep⟩
    ext z; exact AlgHom.equivFieldRange_apply_coe (π.fractionRingAlgHom K) z
  let S_x := {x : X | IsClosed ({x} : Set X) ∧ 1 < π.curveRamificationIdx x}
  have : Finite S_x := @Finite.of_injective S_x _ hfinP.to_subtype
    (fun ⟨x, hx, hram⟩ ↦ ⟨⟨X.closedPointIdeal x, inferInstance⟩,
      by
        change Ideal.comap π.appTop.hom (X.closedPointIdeal x) ≠ ⊥
        rw [← closedPointIdeal_map π x]
        exact closedPointIdeal_ne_bot K (π.isClosed_singleton_map_of_isDominant K hx), hram⟩)
    (fun _ _ h ↦ Subtype.ext <| closedPointIdeal_injective X <|
      congrArg PrimeSpectrum.asIdeal (congrArg Subtype.val h))
  exact Set.toFinite S_x
/-- **Hartshorne Proposition IV.2.2(a) (characteristic zero)**: over a characteristic-zero field
`K`, any dominant `K`-morphism `π : X ⟶ Y` of regular affine curves ramifies finitely. -/
theorem finite_ramifiedClosedPoints (K : Type u) [Field K] [CharZero K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : IsAffineCurveOver (X := X) K] [hY : IsAffineCurveOver (X := Y) K]
    [TauCeti.AlgebraicGeometry.IsRegular X] [TauCeti.AlgebraicGeometry.IsRegular Y]
    (π : X ⟶ Y) [Hom.IsOver π (Spec (.of K))] [IsDominant π] :
    {x : X | IsClosed ({x} : Set X) ∧ 1 < π.curveRamificationIdx x}.Finite := by
  let _ : IsIntegral X := hX.toIsIntegral; let _ : IsIntegral Y := hY.toIsIntegral
  let F := (π.fractionRingAlgHom K).fieldRange
  have : CharZero (FractionRing Γ(X, ⊤)) := ((algebraMap K (FractionRing Γ(X, ⊤))).charZero_iff
    (algebraMap K (FractionRing Γ(X, ⊤))).injective).mp inferInstance
  have : CharZero F := SubsemiringClass.instCharZero F
  have : FiniteDimensional F (FractionRing Γ(X, ⊤)) :=
    π.finiteDimensional_fractionRing_fieldRange K
  exact π.finite_ramifiedClosedPoints_of_isSeparable K inferInstance
/-- Separable branch-locus finiteness for dominant `K`-morphisms of regular affine curves. -/
theorem finite_curveBranchLocus_of_isSeparable (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : IsAffineCurveOver (X := X) K] [hY : IsAffineCurveOver (X := Y) K]
    [TauCeti.AlgebraicGeometry.IsRegular X] [TauCeti.AlgebraicGeometry.IsRegular Y]
    (π : X ⟶ Y) [Hom.IsOver π (Spec (.of K))] [IsDominant π] (hsep :
      have : IsIntegral X := hX.toIsIntegral; have : IsIntegral Y := hY.toIsIntegral
      Algebra.IsSeparable (π.fractionRingAlgHom K).fieldRange (FractionRing Γ(X, ⊤))) :
    π.curveBranchLocus.Finite :=
  (π.finite_ramifiedClosedPoints_of_isSeparable K hsep).image π
/-- Over a field `K` of characteristic zero, `π.curveBranchLocus` is finite. -/
theorem finite_curveBranchLocus (K : Type u) [Field K] [CharZero K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsAffineCurveOver (X := X) K] [IsAffineCurveOver (X := Y) K]
    [TauCeti.AlgebraicGeometry.IsRegular X] [TauCeti.AlgebraicGeometry.IsRegular Y]
    (π : X ⟶ Y) [Hom.IsOver π (Spec (.of K))] [IsDominant π] : π.curveBranchLocus.Finite :=
  (π.finite_ramifiedClosedPoints K).image π
end DominantAndRamification
end Hom

/-! ### Normalization of an affine curve and finiteness of conductor quotients -/

section NormalizationAndConductor
/-- `X.normalization` is canonically over `S` via `X.fromNormalization ≫ (X ↘ S)`. -/
noncomputable instance instOverNormalization {S : Scheme.{u}} (X : Scheme.{u})
    [IsIntegral X] [X.Over S] : X.normalization.Over S := ⟨X.fromNormalization ≫ (X ↘ S)⟩
/-- Structure morphism formula for `X.normalization` over `S`. -/
theorem normalization_over {S : Scheme.{u}} (X : Scheme.{u}) [IsIntegral X] [X.Over S] :
    (X.normalization ↘ S) = X.fromNormalization ≫ (X ↘ S) := by rfl
/-- `X.fromNormalization : X.normalization ⟶ X` is canonically a morphism over `S`. -/
instance instIsOverFromNormalization {S : Scheme.{u}} (X : Scheme.{u})
    [IsIntegral X] [X.Over S] : Hom.IsOver X.fromNormalization S := ⟨rfl⟩
/-- `Γ(X, ⊤)`-algebra on `Γ(X.normalization, ⊤)` via `X.normalizationSectionAlgebra ⊤`. -/
noncomputable instance normalizationTopAlgebra (X : Scheme.{u}) [IsIntegral X] :
    Algebra Γ(X, ⊤) Γ(X.normalization, ⊤) := X.normalizationSectionAlgebra ⊤
/-- Canonical `Γ(X, ⊤)`-algebra isomorphism `Γ(X.normalization, ⊤) ≃ₐ[Γ(X, ⊤)]
integralClosure Γ(X, ⊤) (FractionRing Γ(X, ⊤))` for an affine integral scheme `X`. -/
noncomputable def normalizationTopAlgEquiv (X : Scheme.{u}) [IsIntegral X] [IsAffine X] :
    Γ(X.normalization, ⊤) ≃ₐ[Γ(X, ⊤)] integralClosure Γ(X, ⊤) (FractionRing Γ(X, ⊤)) :=
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have : IsFractionRing Γ(X, ⊤) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X ⊤ (isAffineOpen_top X)
  (X.normalizationSectionAlgEquiv (isAffineOpen_top X)).trans
    (IsLocalization.algEquiv (Γ(X, ⊤))⁰ X.functionField (FractionRing Γ(X, ⊤))).mapIntegralClosure
/-- `X.normalizationTopAlgEquiv` sends `X.fromNormalization.appTop f` to `algebraMap _ _ f`. -/
@[simp] theorem normalizationTopAlgEquiv_fromNormalization_appTop (X : Scheme.{u}) [IsIntegral X]
    [IsAffine X] (f : Γ(X, ⊤)) :
    X.normalizationTopAlgEquiv (X.fromNormalization.appTop f) =
      algebraMap Γ(X, ⊤) (integralClosure Γ(X, ⊤) (FractionRing Γ(X, ⊤))) f :=
  X.normalizationTopAlgEquiv.commutes f
/-- Ring isomorphism `Γ(X.normalization, ⊤)` with the integral closure of `Γ(X, ⊤)`. -/
noncomputable def normalizationTopRingEquiv (X : Scheme.{u}) [IsIntegral X] [IsAffine X] :
    Γ(X.normalization, ⊤) ≃+* integralClosure Γ(X, ⊤) (FractionRing Γ(X, ⊤)) :=
  X.normalizationTopAlgEquiv.toRingEquiv
/-- Global-section pullback along `X.fromNormalization` is injective on an integral scheme `X`. -/
theorem fromNormalization_appTop_injective (X : Scheme.{u}) [IsIntegral X] :
    Function.Injective X.fromNormalization.appTop.hom :=
  X.fromNormalization.appTop_injective_of_isDominant
/-- For an affine curve `X` over `K`, `Γ(X.normalization, ⊤)` is module-finite over `Γ(X, ⊤)`. -/
theorem finite_normalization_top (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] :
    have : IsIntegral X := hX.toIsIntegral
    Module.Finite Γ(X, ⊤) Γ(X.normalization, ⊤) := by
  let _ : IsIntegral X := hX.toIsIntegral; have : IsAffine X := hX.toIsAffine
  have : Algebra.FiniteType K Γ(X, ⊤) := IsAffineCurveOver.finiteType_top K
  have : TauCeti.Ring.IsJapanese Γ(X, ⊤) :=
    TauCeti.Ring.IsUniversallyJapanese.isJapanese (R := K) Γ(X, ⊤)
  have : Module.Finite Γ(X, ⊤) (integralClosure Γ(X, ⊤) (FractionRing Γ(X, ⊤))) :=
    TauCeti.Ring.IsJapanese.finite_integralClosure (R := Γ(X, ⊤))
      (FractionRing Γ(X, ⊤)) (FractionRing Γ(X, ⊤))
  exact Module.Finite.equiv X.normalizationTopAlgEquiv.symm.toLinearEquiv
/-- The normalization `X.normalization` of an affine curve `X` over `K` is an affine curve. -/
instance instIsAffineCurveOverNormalization (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] :
    have : IsIntegral X := hX.toIsIntegral
    X.normalization.IsAffineCurveOver K := by
  let _ : IsIntegral X := hX.toIsIntegral; have : IsAffine X := hX.toIsAffine
  have : IsAffine X.normalization := isAffine_of_isAffineHom X.fromNormalization
  have : Module.Finite Γ(X, ⊤) Γ(X.normalization, ⊤) := finite_normalization_top K
  have : Algebra.FiniteType Γ(X, ⊤) Γ(X.normalization, ⊤) :=
    (RingHom.finiteType_algebraMap (A := Γ(X, ⊤)) (B := Γ(X.normalization, ⊤))).mp
      (RingHom.Finite.finiteType (RingHom.finite_algebraMap.mpr inferInstance))
  have : Algebra.FiniteType K Γ(X, ⊤) := IsAffineCurveOver.finiteType_top K
  have : IsScalarTower K Γ(X, ⊤) Γ(X.normalization, ⊤) := .of_algebraMap_eq fun c ↦
    ((X.fromNormalization.appTopAlgHomAffineCurve K).commutes c).symm
  have hftN : Algebra.FiniteType K Γ(X.normalization, ⊤) :=
    Algebra.FiniteType.trans (S := Γ(X, ⊤)) inferInstance inferInstance
  have : FaithfulSMul Γ(X, ⊤) Γ(X.normalization, ⊤) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (fromNormalization_appTop_injective X)
  have htrN : Algebra.trdeg K Γ(X.normalization, ⊤) = 1 := by
    rw [← trdeg_add_eq K Γ(X, ⊤) (A := Γ(X.normalization, ⊤)),
      trdeg_eq_zero_iff.mpr (Algebra.IsIntegral.isAlgebraic (R := Γ(X, ⊤))),
      add_zero, IsAffineCurveOver.trdeg_top_eq_one K]
  exact (isAffineCurveOver_iff_of_iso K
    (X.normalization.isoSpec : X.normalization ≅ Spec (.of Γ(X.normalization, ⊤)))).mpr
    ((isAffineCurveOver_spec_iff K Γ(X.normalization, ⊤)).mpr ⟨inferInstance, hftN, htrN⟩)
/-- For any affine curve `X` over `K`, `X.normalization` is a regular scheme. -/
theorem isRegular_normalization_of_isAffineCurveOver (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] :
    have : IsIntegral X := hX.toIsIntegral
    TauCeti.AlgebraicGeometry.IsRegular X.normalization := by
  let _ : IsIntegral X := hX.toIsIntegral
  have hcurve : X.normalization.IsAffineCurveOver K := instIsAffineCurveOverNormalization K
  have : X.normalization.IsVarietyOver K := hcurve.toIsVarietyOver
  have : IsNoetherian X.normalization := IsVarietyOver.isNoetherian K
  have htop : topologicalKrullDim X.normalization ≤ 1 := by
    rw [topologicalKrullDim_eq_varietyDim K, hcurve.varietyDim_eq_one, Nat.cast_one]
  exact TauCeti.AlgebraicGeometry.IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one htop
/-- Over a perfect field `K`, `X.normalization` of an affine curve `X` is smooth over `K`. -/
instance instIsSmoothAffineCurveOverNormalization (K : Type u) [Field K] [PerfectField K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] :
    have : IsIntegral X := hX.toIsIntegral
    X.normalization.IsSmoothAffineCurveOver K := by
  let _ : IsIntegral X := hX.toIsIntegral
  have : X.normalization.IsAffineCurveOver K := instIsAffineCurveOverNormalization K
  exact (isSmoothAffineCurveOver_iff_isRegular K).mpr
    (isRegular_normalization_of_isAffineCurveOver K)

/-- For an affine curve `X` over `K` and `I ≠ ⊥`, `Γ(X, ⊤) ⧸ I` is finite-dimensional over `K`. -/
theorem finiteDimensional_quotient_of_ne_bot (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] {I : Ideal Γ(X, ⊤)} (hI : I ≠ ⊥) :
    FiniteDimensional K (Γ(X, ⊤) ⧸ I) := by
  have : IsIntegral X := hX.toIsIntegral; have : IsAffine X := hX.toIsAffine
  let A := Γ(X, ⊤)
  have : IsNoetherianRing A := IsAffineCurveOver.isNoetherianRing_top K
  have : Ring.DimensionLEOne A := IsAffineCurveOver.dimensionLEOne_top K
  have : Algebra.FiniteType K A := IsAffineCurveOver.finiteType_top K
  have hftQ : Algebra.FiniteType K (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  have hfin_min : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A I
  have hint_min : ∀ p ∈ I.minimalPrimes, ∀ a : A,
      ∃ f : Polynomial K, f.Monic ∧ Polynomial.aeval a f ∈ p := fun p hp a ↦ by
    have hp_max : p.IsMaximal := hp.1.1.isMaximal fun h0 ↦ hI (le_bot_iff.mp (h0 ▸ hp.1.2))
    obtain ⟨x, ⟨hx, hxp⟩, -⟩ := existsUnique_isClosed_closedPointIdeal_eq X p
    have : FiniteDimensional K (X.residueField x) := finiteDimensional_residueField_of_isClosed K hx
    let evAlg : A →ₐ[K] X.residueField x :=
      { (X.Γevaluation x).hom with
        commutes' c := by
          rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk, RingHom.comp_apply,
            Scheme.residue_baseRingToStalk]; rfl }
    let liftAlg : (A ⧸ p) →ₐ[K] X.residueField x :=
      Ideal.Quotient.liftₐ p evAlg fun r hr ↦ mem_closedPointIdeal_iff.mp (hxp ▸ hr)
    let _ : Field (A ⧸ p) := Ideal.Quotient.field p
    have : FiniteDimensional K (A ⧸ p) :=
      Module.Finite.of_injective liftAlg.toLinearMap liftAlg.toRingHom.injective
    obtain ⟨f, hf_monic, hf_eval⟩ :=
      Algebra.IsIntegral.isIntegral (R := K) (Ideal.Quotient.mk p a)
    exact ⟨f, hf_monic, Ideal.Quotient.eq_zero_iff_mem.mp
      ((Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ K p) a f).symm.trans hf_eval)⟩
  refine Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨⟨fun q ↦ ?_⟩, hftQ⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q; classical
  choose fP hf_monic hf_mem using fun (p : hfin_min.toFinset) ↦
    hint_min p.1 (hfin_min.mem_toFinset.mp p.2) a
  let F : Polynomial K := ∏ p : hfin_min.toFinset, fP p
  have hF_rad : Polynomial.aeval a F ∈ I.radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]; intro p hp
    let p_sub : hfin_min.toFinset := ⟨p, hfin_min.mem_toFinset.mpr hp⟩
    obtain ⟨g, hg⟩ := Finset.dvd_prod_of_mem (fun q : hfin_min.toFinset ↦ fP q)
      (Finset.mem_univ p_sub)
    change Polynomial.aeval a (∏ i : hfin_min.toFinset, fP i) ∈ p
    rw [hg, map_mul]; exact p.mul_mem_right _ (hf_mem p_sub)
  obtain ⟨n, hn⟩ := hF_rad
  refine ⟨F ^ n, (Polynomial.monic_prod_of_monic _ _ fun p _ ↦ hf_monic p).pow n, ?_⟩
  change Polynomial.aeval ((Ideal.Quotient.mkₐ K I) a) (F ^ n) = 0
  rw [Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ K I) a (F ^ n), map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hn

/-- The conductor ideal of `X` in `X.normalization` (`TauCeti.Algebra.conductor`). -/
noncomputable def conductorIdeal (X : Scheme.{u}) [IsIntegral X] : Ideal Γ(X, ⊤) :=
  TauCeti.Algebra.conductor Γ(X, ⊤) Γ(X.normalization, ⊤)
/-- Definitional formula for `AlgebraicGeometry.Scheme.conductorIdeal`. -/
theorem conductorIdeal_def (X : Scheme.{u}) [IsIntegral X] :
    X.conductorIdeal = TauCeti.Algebra.conductor Γ(X, ⊤) Γ(X.normalization, ⊤) := by rfl
/-- Membership characterization for `X.conductorIdeal`. -/
@[simp, grind =] theorem mem_conductorIdeal_iff {X : Scheme.{u}} [IsIntegral X] {a : Γ(X, ⊤)} :
    a ∈ X.conductorIdeal ↔
      ∀ b : Γ(X.normalization, ⊤), ∃ c : Γ(X, ⊤), a • b = X.fromNormalization.appTop c := by
  rw [conductorIdeal_def, TauCeti.Algebra.mem_conductor_iff]
  exact forall_congr' fun _ ↦ exists_congr fun _ ↦ by rw [Algebra.smul_def, eq_comm]; rfl
/-- For an affine curve `X` over `K`, the conductor ideal `X.conductorIdeal` is nonzero. -/
theorem conductorIdeal_ne_bot (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] :
    have : IsIntegral X := hX.toIsIntegral
    X.conductorIdeal ≠ ⊥ := by
  let _ : IsIntegral X := hX.toIsIntegral; have : IsAffine X := hX.toIsAffine
  let A := Γ(X, ⊤); let AN := Γ(X.normalization, ⊤)
  obtain ⟨s, hs⟩ := (finite_normalization_top K (X := X)).fg_top
  have hex : ∀ b : s, ∃ d : A, d ≠ 0 ∧ d • b.1 ∈ LinearMap.range (Algebra.linearMap A AN) :=
    fun b ↦ by
      obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.surj A⁰ (X.normalizationTopAlgEquiv b.1).1
      refine ⟨d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, c, ?_⟩
      apply X.normalizationTopAlgEquiv.injective; apply Subtype.ext
      rw [Algebra.linearMap_apply, X.normalizationTopAlgEquiv.commutes, map_smul,
        Algebra.smul_def, mul_comm]; exact hcd.symm
  classical
  choose d hd_ne hd_mem using hex
  let D : A := ∏ b : s, d b
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ ↦ hd_ne b
  have hD_cond : D ∈ X.conductorIdeal := by
    let M : Submodule A AN :=
      (LinearMap.range (Algebra.linearMap A AN)).comap (LinearMap.lsmul A AN D)
    have hsM : (s : Set AN) ⊆ M := fun b hb ↦ by
      let b_sub : s := ⟨b, hb⟩
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ b_sub)
      obtain ⟨c, hc⟩ := hd_mem b_sub
      change (∏ i : s, d i) • b ∈ LinearMap.range (Algebra.linearMap A AN)
      rw [hq, mul_comm, mul_smul, ← hc]; exact Submodule.smul_mem _ q ⟨c, rfl⟩
    have hMtop : M = ⊤ := top_unique (hs ▸ Submodule.span_le.mpr hsM)
    rw [mem_conductorIdeal_iff]; intro b
    obtain ⟨c, hc⟩ := (hMtop ▸ Submodule.mem_top : b ∈ M); exact ⟨c, hc.symm⟩
  exact fun hbot ↦ hD_ne (Ideal.mem_bot.mp (hbot ▸ hD_cond))
/-- For an affine curve `X` over `K`, `Γ(X, ⊤) ⧸ X.conductorIdeal` is finite-dimensional
over `K`. -/
theorem finiteDimensional_quotient_conductorIdeal (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] :
    have : IsIntegral X := hX.toIsIntegral
    FiniteDimensional K (Γ(X, ⊤) ⧸ X.conductorIdeal) :=
  let _ : IsIntegral X := hX.toIsIntegral
  finiteDimensional_quotient_of_ne_bot K (conductorIdeal_ne_bot K)
/-- For an affine curve `X` over `K`, the extended conductor quotient in `Γ(X.normalization, ⊤)`
is finite-dimensional over `K`. -/
theorem finiteDimensional_quotient_map_conductorIdeal (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [hX : X.IsAffineCurveOver K] :
    have : IsIntegral X := hX.toIsIntegral
    FiniteDimensional K
      (Γ(X.normalization, ⊤) ⧸ Ideal.map X.fromNormalization.appTop.hom X.conductorIdeal) := by
  let _ : IsIntegral X := hX.toIsIntegral
  have : X.normalization.IsAffineCurveOver K := instIsAffineCurveOverNormalization K
  refine finiteDimensional_quotient_of_ne_bot K fun hbot ↦ ?_
  obtain ⟨a, ha_mem, ha_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (conductorIdeal_ne_bot K (X := X))
  have h0 : X.fromNormalization.appTop a = 0 :=
    Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem _ ha_mem)
  exact ha_ne (fromNormalization_appTop_injective X (h0.trans (map_zero _).symm))

end NormalizationAndConductor

/-! ### `[Nontrivial]` separation and ramification witnesses -/

section Witnesses

/-- `Spec (.of K)` is a smooth affine variety over `K` that is not an affine curve (`0 ≠ 1`). -/
theorem not_isAffineCurveOver_spec_self (K : Type u) [Field K] :
    ¬ (Spec (.of K)).IsAffineCurveOver K := fun h ↦
  zero_ne_one ((varietyDim_spec_self K).symm.trans h.varietyDim_eq_one)
/-- The squaring morphism $\mathbb{A}^1_K \to \mathbb{A}^1_K$ induced by $T \mapsto T^2$. -/
noncomputable def affineLineSquaringHom (K : Type u) [Field K] :
    Spec (.of (Polynomial K)) ⟶ Spec (.of (Polynomial K)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial K)).toRingHom)
/-- `affineLineSquaringHom K` is a morphism over `Spec (.of K)`. -/
instance instIsOverAffineLineSquaringHom (K : Type u) [Field K] :
    Hom.IsOver (affineLineSquaringHom K) (Spec (.of K)) := ⟨by
  rw [affineLineSquaringHom, specOverSpec_over, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro x
  exact (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial K)).commutes x⟩
/-- `affineLineSquaringHom K` is dominant. -/
instance instIsDominantAffineLineSquaringHom (K : Type u) [Field K] :
    IsDominant (affineLineSquaringHom K) := by
  refine isDominant_specMap_of_injective _ (transcendental_iff_injective.mp fun ⟨q, hq0, hq⟩ ↦ ?_)
  have hcomp : Polynomial.aeval (Polynomial.X ^ 2 : Polynomial K) q =
      q.comp (Polynomial.X ^ 2) := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.comp, Polynomial.eval₂_eq_sum_range]
    simp [Algebra.smul_def]
  exact hq0 ((Polynomial.comp_eq_zero_iff.mp (hcomp ▸ hq)).resolve_right fun h ↦ by
    have hd : (Polynomial.X ^ 2 : Polynomial K).natDegree = 2 := Polynomial.natDegree_X_pow 2
    rw [h.2, Polynomial.natDegree_C] at hd; exact absurd hd (by decide))
/-- The closed origin point `(X)` of the affine line `Spec (.of (Polynomial K))`. -/
noncomputable def affineLineClosedOrigin (K : Type u) [Field K] : Spec (.of (Polynomial K)) :=
  ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
/-- On $\mathbb{A}^1_K$, $T \mapsto T^2$ ramifies with index `2` at `affineLineClosedOrigin K`,
witnessing non-vacuity of `1 < curveRamificationIdx` and `finite_ramifiedClosedPoints`. -/
theorem curveRamificationIdx_affineLineSquaringHom_origin (K : Type u) [Field K] :
    IsClosed ({affineLineClosedOrigin K} : Set (Spec (.of (Polynomial K)))) ∧
      (affineLineSquaringHom K).curveRamificationIdx (affineLineClosedOrigin K) = 2 := by
  let A1 := Spec (.of (Polynomial K)); let origin := affineLineClosedOrigin K
  have hclosed : IsClosed ({origin} : Set A1) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal origin).mpr
      (PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X)
  refine ⟨hclosed, ?_⟩
  have : TauCeti.AlgebraicGeometry.IsRegular A1 :=
    IsSmoothAffineCurveOver.isRegular K (X := Spec (.of (Polynomial K)))
  have himg : affineLineSquaringHom K origin = origin := PrimeSpectrum.ext <| by
    change Ideal.comap (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial K)).toRingHom
      (Ideal.span {Polynomial.X}) = Ideal.span {Polynomial.X}
    ext f; simp only [Ideal.mem_comap, Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
    have h0 : (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial K) f).coeff 0 = f.coeff 0 := by
      induction f using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial n a => rcases n with _ | n <;> simp [pow_succ]
    change (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial K) f).coeff 0 = 0 ↔ _; rw [h0]
  let X_sec : Γ(A1, ⊤) := (Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X
  let s : A1.stalkSubalgebra origin := algebraMap _ _ X_sec
  have hideal_orig : A1.closedPointIdeal origin = Ideal.span {X_sec} := by
    apply Ideal.comap_injective_of_surjective (Scheme.ΓSpecIso (.of (Polynomial K))).inv.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (Polynomial K))).inv).2
    rw [comap_ΓSpecIso_inv_closedPointIdeal]
    let eIso := (Scheme.ΓSpecIso (.of (Polynomial K))).commRingCatIsoToRingEquiv.symm
    have hmap : Ideal.map eIso.toRingHom (Ideal.span {Polynomial.X}) = Ideal.span {X_sec} := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    change Ideal.span {Polynomial.X} = _; symm
    exact hmap ▸ Ideal.comap_map_of_bijective eIso eIso.bijective
  have : IsDiscreteValuationRing (A1.stalkSubalgebra origin) :=
    isDiscreteValuationRing_stalkSubalgebra K (X := Spec (.of (Polynomial K))) hclosed
  have hs_max : IsLocalRing.maximalIdeal (A1.stalkSubalgebra origin) = Ideal.span {s} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (A1.closedPointIdeal origin)
      (A1.stalkSubalgebra origin), hideal_orig, Ideal.map_span, Set.image_singleton]
  have hs_ne : s ≠ 0 := fun hs0 ↦ (Polynomial.X_ne_zero (R := K)) <| by
    have hs0' : algebraMap _ (A1.stalkSubalgebra origin) X_sec =
        algebraMap _ (A1.stalkSubalgebra origin) (0 : Γ(A1, ⊤)) := by simpa [s] using hs0
    have hX0 := IsLocalization.injective _
      (A1.closedPointIdeal origin).primeCompl_le_nonZeroDivisors hs0'
    simpa [X_sec] using congrArg (Scheme.ΓSpecIso (.of (Polynomial K))).hom hX0
  have hs_irr : Irreducible s :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal s hs_ne hs_max
  let t : A1.stalkSubalgebra (affineLineSquaringHom K origin) := algebraMap _ _ X_sec
  have ht_irr : Irreducible t := by revert t; rw [himg]; exact hs_irr
  have hmap_t : (affineLineSquaringHom K).stalkSubalgebraMap origin t =
      (1 : (A1.stalkSubalgebra origin)ˣ) * s ^ 2 := by
    rw [Units.val_one, one_mul]
    change (affineLineSquaringHom K).stalkSubalgebraMap origin (algebraMap _ _ X_sec) = s ^ 2
    rw [Hom.stalkSubalgebraMap_algebraMap, ← map_pow]; congr 1
    let sqHom : CommRingCat.of (Polynomial K) ⟶ CommRingCat.of (Polynomial K) :=
      CommRingCat.ofHom (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial K)).toRingHom
    have happ := congr($(Scheme.ΓSpecIso_inv_naturality sqHom) Polynomial.X)
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at happ
    change (affineLineSquaringHom K).appTop X_sec = X_sec ^ 2
    dsimp [affineLineSquaringHom, sqHom, X_sec] at happ ⊢; rw [← happ]
    change (Scheme.ΓSpecIso (.of (Polynomial K))).inv (Polynomial.aeval _ Polynomial.X) = _
    rw [Polynomial.aeval_X, map_pow]
  exact (affineLineSquaringHom K).curveRamificationIdx_eq_of_unit_mul_pow K
    (X := Spec (.of (Polynomial K))) (Y := Spec (.of (Polynomial K))) hclosed ht_irr hs_irr hmap_t

end Witnesses
end Scheme
end AlgebraicGeometry
end
