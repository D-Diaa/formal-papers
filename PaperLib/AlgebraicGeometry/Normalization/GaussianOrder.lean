module

public import PaperLib.AlgebraicGeometry.Normalization.Conductor
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import Mathlib.Algebra.Field.ZMod

/-!
# Affine Normalization and Gaussian Orders `ℤ[n i]`

This module establishes the canonical identification of the absolute normalization of an integral
affine scheme with the spectrum of its integral closure, and develops the arithmetic and
scheme-theoretic normalization theory of the Gaussian orders `ℤ[n i] = {a + n b i | a, b ∈ ℤ} ⊆
ℤ[i]`.

## Main declarations

* `PaperLib.AlgebraicGeometry.Normalization.specNormalizationIso`,
  `specNormalizationIso_inv_specMap`, `specNormalizationIso_hom_fromNormalization`,
  `specNormalizationIso_hom_eq_liftNormalization`,
  `isIso_liftNormalization_of_isIntegralClosure`: canonical isomorphism
  `Spec B ≅ (Spec A).normalization` whenever `B` is the integral closure of an integral domain `A`
  in a fraction field `K` of `A`.
* `PaperLib.AlgebraicGeometry.Normalization.GaussianOrder.order`, `gen`,
  `normalizationMap`, `normalizationHom`, `basicOpen`: the subring `ℤ[n i] ⊆ ℤ[i]`, its generator
  `n i`, the induced morphism `Spec ℤ[i] ⟶ Spec ℤ[n i]`, and the distinguished open `D(n)`.
* `PaperLib.AlgebraicGeometry.Normalization.GaussianOrder.mem_order_iff`, `conductor_set_eq`,
  `conductor_order_eq`, `conductorIdeal_order_eq`, `ringNormalLocus_order_eq`,
  `normalLocus_spec_order_eq`, `conductorOpen_normalizationHom_eq`,
  `isIso_morphismRestrict_normalizationHom_basicOpen`, `normalizationIso`,
  `unique_fiber_outside`, `not_isNormalScheme_spec_order`: integral closure, conductor ideals,
  normal locus `D(n)`, unique unramified fibers outside `V(n)`, and non-normality for `n > 1`.
* `PaperLib.AlgebraicGeometry.Normalization.GaussianOrder.prime3`, `prime5`,
  `fifteen_mem_iff_prime3_or_prime5`, `fiber_prime5_iff`, `fiber_prime5_encard`,
  `fiber_prime3_iff`, `existsUnique_fiber_prime3`, `fiber_prime3_encard`,
  `normalization_spec_order15`: explicit singular-fiber analysis for `n = 15`, contrasting the
  inert singleton fiber `(3)` over `p₃ = (3, 15i)` with the split two-point fiber `(2 ± i)` over
  `p₅ = (5, 15i)`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.Normalization

section AffineNormalization

open scoped nonZeroDivisors

universe u

private noncomputable def affineNormalizationSectionRingEquiv
    (A : Type u) [CommRing A] [IsDomain A]
    (B : Type u) [CommRing B] [Algebra A B]
    (K : Type*) [Field K] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [IsFractionRing A K] [IsIntegralClosure B A K] :
    { e : B ≃+* Γ((Spec (.of A)).normalization, ⊤) //
      ∀ a : A,
        e (algebraMap A B a) =
          (Spec (.of A)).fromNormalization.appTop ((Scheme.ΓSpecIso (.of A)).inv a) } := by
  let X := Spec (.of A)
  let γX := X.fromSpecStalk (genericPoint X)
  let eA : A ≃+* Γ(X, ⊤) := (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
  let _ : Algebra Γ(X, ⊤) Γ(Spec X.functionField, γX ⁻¹ᵁ ⊤) := (γX.app ⊤).hom.toAlgebra
  have hη : genericPoint X ∈ (⊤ : X.Opens) := trivial
  let ι : X.functionField ⟶ Γ(Spec X.functionField, γX ⁻¹ᵁ ⊤) :=
    (Scheme.ΓSpecIso X.functionField).inv ≫
      (Spec X.functionField).presheaf.map (homOfLE (le_top : γX ⁻¹ᵁ ⊤ ≤ ⊤)).op
  have _ := TauCeti.AlgebraicGeometry.Scheme.isIso_presheaf_map_fromSpecStalk_preimage_le_top hη
  have key : γX.app ⊤ = X.germToFunctionField ⊤ ≫ ι := Scheme.fromSpecStalk_app hη
  let eK : X.functionField ≃ₐ[Γ(X, ⊤)] Γ(Spec X.functionField, γX ⁻¹ᵁ ⊤) :=
    AlgEquiv.ofBijective ⟨ι.hom, fun a ↦ (ConcreteCategory.congr_hom key a).symm⟩
      (ConcreteCategory.bijective_of_isIso ι)
  have hFracΓApp : IsFractionRing Γ(X, ⊤) Γ(Spec X.functionField, γX ⁻¹ᵁ ⊤) :=
    TauCeti.AlgebraicGeometry.Scheme.isFractionRing_app_fromSpecStalk_genericPoint
      (isAffineOpen_top X)
  have hFracΓ : IsFractionRing Γ(X, ⊤) X.functionField :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors Γ(X, ⊤)) eK.symm
  let _ : Algebra A X.functionField := ((X.germToFunctionField ⊤).hom.comp eA.toRingHom).toAlgebra
  have hFracA : IsFractionRing A X.functionField := by
    constructor
    constructor
    · intro y
      have hy : eA y.1 ∈ nonZeroDivisors Γ(X, ⊤) := by
        refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero y.2 ?_
        exact eA.injective (h0.trans (map_zero eA).symm)
      exact IsLocalization.map_units X.functionField (⟨eA y.1, hy⟩ : nonZeroDivisors Γ(X, ⊤))
    · intro z
      obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors Γ(X, ⊤)) z
      have hs : eA.symm s.1 ∈ nonZeroDivisors A := by
        refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero s.2 ?_
        exact eA.symm.injective (h0.trans (map_zero eA.symm).symm)
      refine ⟨⟨eA.symm a, ⟨eA.symm s.1, hs⟩⟩, ?_⟩
      change z * algebraMap Γ(X, ⊤) X.functionField (eA (eA.symm s.1)) =
        algebraMap Γ(X, ⊤) X.functionField (eA (eA.symm a))
      simpa using hzs
    · intro x y hxy
      have hΓ : eA x = eA y := IsFractionRing.injective Γ(X, ⊤) X.functionField hxy
      exact ⟨1, by simp [eA.injective hΓ]⟩
  let eFrac : K ≃ₐ[A] X.functionField :=
    IsLocalization.algEquiv (nonZeroDivisors A) K X.functionField
  let eIC : B ≃ₐ[A] integralClosure A X.functionField :=
    (IsIntegralClosure.equiv A B K (integralClosure A K)).trans eFrac.mapIntegralClosure
  have hIntIff : ∀ z : X.functionField,
      _root_.IsIntegral A z ↔ _root_.IsIntegral Γ(X, ⊤) z := by
    intro z
    constructor
    · rintro ⟨p, hp, hpe⟩
      refine ⟨p.map eA.toRingHom, hp.map _, ?_⟩
      rwa [Polynomial.eval₂_map]
    · rintro ⟨p, hp, hpe⟩
      refine ⟨p.map eA.symm.toRingHom, hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp :
          ((X.germToFunctionField ⊤).hom.comp eA.toRingHom).comp eA.symm.toRingHom =
            (X.germToFunctionField ⊤).hom := by
        apply RingHom.ext
        intro r
        change (X.germToFunctionField ⊤).hom (eA (eA.symm r)) = (X.germToFunctionField ⊤).hom r
        rw [eA.apply_symm_apply]
      change Polynomial.eval₂
          (((X.germToFunctionField ⊤).hom.comp eA.toRingHom).comp eA.symm.toRingHom) z p = 0
      rwa [hcomp]
  let eShift : integralClosure A X.functionField ≃+* integralClosure Γ(X, ⊤) X.functionField :=
    { toFun := fun x ↦ ⟨x.1, (hIntIff x.1).mp x.2⟩
      invFun := fun y ↦ ⟨y.1, (hIntIff y.1).mpr y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eNorm : Γ(X.normalization, X.fromNormalization ⁻¹ᵁ ⊤) ≃ₐ[Γ(X, ⊤)]
      integralClosure Γ(X, ⊤) X.functionField :=
    X.normalizationSectionAlgEquiv (isAffineOpen_top X)
  refine ⟨eIC.toRingEquiv.trans (eShift.trans eNorm.symm.toRingEquiv), fun a ↦ ?_⟩
  change eNorm.symm (eShift (eIC (algebraMap A B a))) = X.fromNormalization.appTop (eA a)
  rw [eIC.commutes]
  have hShift : eShift (algebraMap A (integralClosure A X.functionField) a) =
      algebraMap Γ(X, ⊤) (integralClosure Γ(X, ⊤) X.functionField) (eA a) := Subtype.ext rfl
  rw [hShift, eNorm.symm.commutes, Scheme.algebraMap_normalizationSection_apply]
  rfl

private lemma isDomain_of_isIntegralClosure
    (A : Type u) [CommRing A]
    (B : Type u) [CommRing B]
    (K : Type*) [Field K] [Algebra A K] [Algebra B K]
    [IsIntegralClosure B A K] :
    IsDomain B :=
  Function.Injective.isDomain (algebraMap B K) (IsIntegralClosure.algebraMap_injective B A K)

private lemma isIntegrallyClosed_of_isIntegralClosure
    (A : Type u) [CommRing A] [IsDomain A]
    (B : Type u) [CommRing B] [Algebra A B]
    (K : Type*) [Field K] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [IsFractionRing A K] [IsIntegralClosure B A K] :
    IsIntegrallyClosed B := by
  have _ : IsDomain B := isDomain_of_isIntegralClosure A B K
  have hFracB : IsFractionRing B K :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K K B
  rw [isIntegrallyClosed_iff K]
  intro x hx
  have _ : Algebra.IsIntegral A B := ⟨IsIntegralClosure.isIntegral A K⟩
  have hxA : _root_.IsIntegral A x := isIntegral_trans x hx
  exact (IsIntegralClosure.isIntegral_iff).mp hxA

/-- Whenever `B` is the integral closure of an integral domain `A` in a fraction field `K` of `A`,
`Spec B` is canonically isomorphic to the absolute normalization `(Spec A).normalization`. -/
noncomputable def specNormalizationIso
    (A : Type u) [CommRing A] [IsDomain A]
    (B : Type u) [CommRing B] [Algebra A B]
    (K : Type*) [Field K] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [IsFractionRing A K] [IsIntegralClosure B A K] :
    Spec (.of B) ≅ (Spec (.of A)).normalization :=
  have _ : IsAffine (Spec (.of A)).normalization :=
    isAffine_of_isAffineHom (Spec (.of A)).fromNormalization
  ((Spec (.of A)).normalization.isoSpec ≪≫
    Scheme.Spec.mapIso
      (affineNormalizationSectionRingEquiv A B K).1.toCommRingCatIso.op).symm

/-- Compatibility of `(specNormalizationIso A B K).inv` with `Spec.map (algebraMap A B)` and
`(Spec A).fromNormalization`. -/
@[reassoc (attr := simp)]
theorem specNormalizationIso_inv_specMap
    (A : Type u) [CommRing A] [IsDomain A]
    (B : Type u) [CommRing B] [Algebra A B]
    (K : Type*) [Field K] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [IsFractionRing A K] [IsIntegralClosure B A K] :
    (specNormalizationIso A B K).inv ≫
        Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      (Spec (.of A)).fromNormalization := by
  let X := Spec (.of A)
  have _ : IsAffine X.normalization := isAffine_of_isAffineHom X.fromNormalization
  let e := (affineNormalizationSectionRingEquiv A B K).1
  change (X.normalization.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A B)) = X.fromNormalization
  rw [Category.assoc, ← Spec.map_comp]
  have hring : CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom e.toRingHom =
      (Scheme.ΓSpecIso (.of A)).inv ≫ X.fromNormalization.appTop := by
    apply CommRingCat.hom_ext
    ext a
    exact (affineNormalizationSectionRingEquiv A B K).2 a
  rw [hring, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality X.fromNormalization,
    Category.assoc]
  change X.fromNormalization ≫ X.toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of A)).inv =
    X.fromNormalization
  rw [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- Compatibility of `(specNormalizationIso A B K).hom` with `(Spec A).fromNormalization` and
`Spec.map (algebraMap A B)`. -/
@[reassoc (attr := simp)]
theorem specNormalizationIso_hom_fromNormalization
    (A : Type u) [CommRing A] [IsDomain A]
    (B : Type u) [CommRing B] [Algebra A B]
    (K : Type*) [Field K] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [IsFractionRing A K] [IsIntegralClosure B A K] :
    (specNormalizationIso A B K).hom ≫ (Spec (.of A)).fromNormalization =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
  rw [← specNormalizationIso_inv_specMap A B K, Iso.hom_inv_id_assoc]

/-- The forward isomorphism `(specNormalizationIso A B K).hom` coincides with the universal
normalization lift `(Spec.map (algebraMap A B)).liftNormalization`. -/
theorem specNormalizationIso_hom_eq_liftNormalization
    (A : Type u) [CommRing A] [IsDomain A]
    (B : Type u) [CommRing B] [Algebra A B]
    (K : Type*) [Field K] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [IsFractionRing A K] [IsIntegralClosure B A K]
    [IsIntegral (Spec (.of B))] [TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of B))]
    [IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    (specNormalizationIso A B K).hom =
      (Spec.map (CommRingCat.ofHom (algebraMap A B))).liftNormalization :=
  Scheme.Hom.eq_liftNormalization (specNormalizationIso_hom_fromNormalization A B K)

/-- Whenever `B` is the integral closure of an integral domain `A` in a fraction field `K` of `A`,
the universal normalization lift `(Spec.map (algebraMap A B)).liftNormalization` is an
isomorphism. -/
theorem isIso_liftNormalization_of_isIntegralClosure
    (A : Type u) [CommRing A] [IsDomain A]
    (B : Type u) [CommRing B] [Algebra A B]
    (K : Type*) [Field K] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [IsFractionRing A K] [IsIntegralClosure B A K]
    [IsIntegral (Spec (.of B))] [TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of B))]
    [IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A B)))] :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap A B))).liftNormalization := by
  rw [← specNormalizationIso_hom_eq_liftNormalization A B K]
  infer_instance

/-- Whenever `B` is the integral closure of an integral domain `A` in a fraction field `K` of `A`,
`B` is an integrally closed domain and `Spec B` is a normal integral scheme. -/
theorem isNormalScheme_spec_of_isIntegralClosure
    (A : Type u) [CommRing A] [IsDomain A]
    (B : Type u) [CommRing B] [Algebra A B]
    (K : Type*) [Field K] [Algebra A K] [Algebra B K]
    [IsScalarTower A B K] [IsFractionRing A K] [IsIntegralClosure B A K] :
    IsDomain B ∧ IsIntegrallyClosed B ∧
      TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of B)) := by
  have _ : IsDomain B := isDomain_of_isIntegralClosure A B K
  have hIC : IsIntegrallyClosed B := isIntegrallyClosed_of_isIntegralClosure A B K
  exact ⟨inferInstance, hIC, (TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff (.of B)).mpr hIC⟩

end AffineNormalization

namespace GaussianOrder

section Definitions

/-- The Gaussian order `ℤ[n i]`, defined as the subring of `GaussianInt` generated by `n i`. -/
@[expose]
def order (n : ℕ) : Subring GaussianInt :=
  Subring.closure {⟨0, n⟩}

/-- The generator `n i` viewed inside `ℤ[n i]`. -/
@[expose]
def gen (n : ℕ) : order n :=
  ⟨⟨0, n⟩, Subring.subset_closure (Set.mem_singleton _)⟩

/-- Coercion of `gen n` to `GaussianInt` equals `⟨0, n⟩`. -/
@[simp, grind =]
theorem coe_gen (n : ℕ) : (gen n : GaussianInt) = ⟨0, (n : ℤ)⟩ := rfl

/-- The normalization map `PrimeSpectrum ℤ[i] → PrimeSpectrum ℤ[n i]` induced by the inclusion
`ℤ[n i] ↪ ℤ[i]`. -/
@[expose]
def normalizationMap (n : ℕ) : PrimeSpectrum GaussianInt → PrimeSpectrum (order n) :=
  PrimeSpectrum.comap (order n).subtype

/-- Evaluation of `normalizationMap n` on a prime `q : PrimeSpectrum GaussianInt`. -/
@[simp, grind =]
theorem normalizationMap_apply (n : ℕ) (q : PrimeSpectrum GaussianInt) :
    normalizationMap n q = PrimeSpectrum.comap (order n).subtype q := rfl

/-- The normalization morphism of affine schemes `Spec ℤ[i] ⟶ Spec ℤ[n i]`. -/
@[expose]
noncomputable def normalizationHom (n : ℕ) :
    Spec (CommRingCat.of GaussianInt) ⟶ Spec (CommRingCat.of (order n)) :=
  Spec.map (CommRingCat.ofHom (order n).subtype)

/-- On underlying points, `(normalizationHom n).base` agrees with `normalizationMap n`. -/
@[simp]
theorem normalizationHom_base_apply (n : ℕ) (q : PrimeSpectrum GaussianInt) :
    (normalizationHom n).base q = normalizationMap n q := rfl

/-- The distinguished open `D(n) ⊆ Spec ℤ[n i]`. -/
@[expose]
noncomputable def basicOpen (n : ℕ) : (Spec (.of (order n))).Opens :=
  PrimeSpectrum.basicOpen (n : order n)

/-- A prime `p : Spec ℤ[n i]` lies in `basicOpen n` if and only if `(n : order n) ∉ p.asIdeal`. -/
@[simp]
theorem mem_basicOpen_iff (n : ℕ) (p : Spec (.of (order n))) :
    p ∈ basicOpen n ↔ (n : order n) ∉ p.asIdeal := Iff.rfl

end Definitions

section IntegralClosureAndConductor

/-- Membership characterization: a Gaussian integer `x = a + bi` lies in `ℤ[n i]` iff `n ∣ b`. -/
@[simp]
theorem mem_order_iff (n : ℕ) (x : GaussianInt) : x ∈ order n ↔ (n : ℤ) ∣ x.im := by
  constructor
  · intro hx
    refine Subring.closure_induction (hx := hx) ?_ ?_ ?_ ?_ ?_ ?_
    · rintro y rfl
      exact dvd_refl (n : ℤ)
    · exact dvd_zero (n : ℤ)
    · exact dvd_zero (n : ℤ)
    · intro a b _ _ ha hb
      exact dvd_add ha hb
    · intro a _ ha
      exact dvd_neg.mpr ha
    · intro a b _ _ ha hb
      change (n : ℤ) ∣ a.re * b.im + a.im * b.re
      exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)
  · rintro ⟨k, hk⟩
    have hEq : x = (x.re : GaussianInt) + (k : GaussianInt) * ⟨0, (n : ℤ)⟩ := by
      ext
      · simp
      · simp [hk, mul_comm]
    rw [hEq]
    exact (order n).add_mem (intCast_mem (order n) x.re)
      ((order n).mul_mem (intCast_mem (order n) k) (Subring.subset_closure (Set.mem_singleton _)))

private lemma natCast_mul_mem_order (n : ℕ) (y : GaussianInt) :
    (n : GaussianInt) * y ∈ order n := by
  rw [mem_order_iff]
  exact ⟨y.im, by simp⟩

/-- The conductor set `{x ∈ ℤ[i] | x · ℤ[i] ⊆ ℤ[n i]}` equals the principal ideal `n ℤ[i]`. -/
theorem conductor_set_eq (n : ℕ) :
    {x : GaussianInt | ∀ y : GaussianInt, x * y ∈ order n} =
      (Ideal.span {(n : GaussianInt)} : Set GaussianInt) := by
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Ideal.mem_span_singleton]
  constructor
  · intro hx
    have h1 : x * 1 ∈ order n := hx 1
    have hi : x * ⟨0, 1⟩ ∈ order n := hx ⟨0, 1⟩
    rw [mem_order_iff] at h1 hi
    rcases h1 with ⟨b, hb⟩
    rcases hi with ⟨a, ha⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext
    · simpa using ha
    · simpa using hb
  · rintro ⟨z, rfl⟩ y
    rw [mul_assoc]
    exact natCast_mul_mem_order n (z * y)

/-- As an ideal of `ℤ[n i]`, the conductor `TauCeti.Algebra.conductor (order n) GaussianInt`
equals `(n, n i)`. -/
theorem conductor_order_eq (n : ℕ) :
    TauCeti.Algebra.conductor (order n) GaussianInt = Ideal.span {(n : order n), gen n} := by
  ext a
  rw [TauCeti.Algebra.mem_conductor_iff]
  constructor
  · intro ha
    have hmem : (a : GaussianInt) ∈ Ideal.span {(n : GaussianInt)} := by
      have hset : (a : GaussianInt) ∈ {x : GaussianInt | ∀ y : GaussianInt, x * y ∈ order n} := by
        intro y
        obtain ⟨c, hc⟩ := ha y
        exact hc ▸ c.2
      rwa [conductor_set_eq] at hset
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem
    have hEq : a = (z.re : order n) * (n : order n) + (z.im : order n) * gen n := by
      apply Subtype.ext
      change (a : GaussianInt) =
        (z.re : GaussianInt) * (n : GaussianInt) + (z.im : GaussianInt) * ⟨0, (n : ℤ)⟩
      rw [hz]
      ext <;> simp [mul_comm]
    rw [hEq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · intro ha b
    have hn : (a : GaussianInt) ∈ Ideal.span {(n : GaussianInt)} := by
      refine Submodule.span_induction (hx := ha) ?_ ?_ ?_ ?_
      · rintro x (rfl | rfl)
        · exact Ideal.mem_span_singleton_self (n : GaussianInt)
        · refine Ideal.mem_span_singleton.mpr ⟨⟨0, 1⟩, ?_⟩
          ext <;> simp
      · exact Ideal.zero_mem _
      · intro x y _ _ hx hy
        exact Ideal.add_mem _ hx hy
      · intro r x _ hx
        exact Ideal.mul_mem_left _ (r : GaussianInt) hx
    have hmem : (a : GaussianInt) * b ∈ order n := by
      have hset : (a : GaussianInt) ∈ {x : GaussianInt | ∀ y : GaussianInt, x * y ∈ order n} := by
        rwa [conductor_set_eq]
      exact hset b
    exact ⟨⟨(a : GaussianInt) * b, hmem⟩, rfl⟩

/-- `Frac ℤ[i]` is the fraction field of `ℤ[n i]` whenever `n ≠ 0`. -/
scoped instance instIsFractionRingOrder (n : ℕ) [NeZero n] :
    IsFractionRing (order n) (FractionRing GaussianInt) := by
  constructor
  constructor
  · intro y
    apply IsUnit.mk0
    change algebraMap GaussianInt (FractionRing GaussianInt) y.1.1 ≠ 0
    intro h
    have hy0 : (y : order n) = 0 :=
      Subtype.ext ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h)
    exact nonZeroDivisors.ne_zero y.2 hy0
  · intro z
    obtain ⟨a, b, hb, hzb⟩ := IsFractionRing.div_surjective (A := GaussianInt) z
    have hnne : (n : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hb0 : (b : GaussianInt) ≠ 0 := nonZeroDivisors.ne_zero hb
    have hnb_ne : (n : GaussianInt) * b ≠ 0 := mul_ne_zero hnne hb0
    let x₁ : order n := ⟨(n : GaussianInt) * a, natCast_mul_mem_order n a⟩
    let x₂ : nonZeroDivisors (order n) :=
      ⟨⟨(n : GaussianInt) * b, natCast_mul_mem_order n b⟩,
        mem_nonZeroDivisors_of_ne_zero fun h ↦ hnb_ne (congrArg Subtype.val h)⟩
    refine ⟨⟨x₁, x₂⟩, ?_⟩
    change z * algebraMap GaussianInt (FractionRing GaussianInt) ((n : GaussianInt) * b) =
      algebraMap GaussianInt (FractionRing GaussianInt) ((n : GaussianInt) * a)
    rw [map_mul, map_mul, ← hzb]
    have hnf : algebraMap GaussianInt (FractionRing GaussianInt) (n : GaussianInt) ≠ 0 := fun h ↦
      hnne ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h)
    have hbf : algebraMap GaussianInt (FractionRing GaussianInt) b ≠ 0 := fun h ↦
      hb0 ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h)
    field_simp
  · intro x y h
    have hxy : x = y :=
      Subtype.ext (IsFractionRing.injective GaussianInt (FractionRing GaussianInt) h)
    exact ⟨1, by simp [hxy]⟩

/-- Every Gaussian integer is integral over `ℤ[n i]`. -/
theorem isIntegral_gaussianInt_over_order (n : ℕ) (y : GaussianInt) :
    _root_.IsIntegral (order n) y := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 * y.re : order n) * Polynomial.X +
    Polynomial.C (y.re ^ 2 + y.im ^ 2 : order n), ?_, ?_⟩
  · monicity!
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
    change y ^ 2 - (2 * y.re : GaussianInt) * y + (y.re ^ 2 + y.im ^ 2 : GaussianInt) = 0
    ext <;> simp [sq] <;> ring

/-- `ℤ[i]` is the integral closure of `ℤ[n i]` in `Frac ℤ[i]`. -/
scoped instance instIsIntegralClosureGaussianIntOrder (n : ℕ) :
    IsIntegralClosure GaussianInt (order n) (FractionRing GaussianInt) := by
  constructor
  · exact IsFractionRing.injective GaussianInt (FractionRing GaussianInt)
  · intro x
    constructor
    · intro hx
      have hx' : _root_.IsIntegral GaussianInt x := _root_.IsIntegral.tower_top hx
      exact IsIntegralClosure.isIntegral_iff.mp hx'
    · rintro ⟨y, rfl⟩
      exact _root_.IsIntegral.map
        (IsScalarTower.toAlgHom (order n) GaussianInt (FractionRing GaussianInt))
        (isIntegral_gaussianInt_over_order n y)

/-- `ℤ[i]` is a finite `ℤ[n i]`-module (generated by `{1, i}`). -/
scoped instance instModuleFiniteGaussianIntOrder (n : ℕ) : Module.Finite (order n) GaussianInt := by
  refine Module.Finite.of_fg_top ?_
  rw [Submodule.fg_iff_exists_fin_generating_family]
  refine ⟨2, ![1, ⟨0, 1⟩], ?_⟩
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hEq :
      x = (x.re : order n) • (1 : GaussianInt) + (x.im : order n) • (⟨0, 1⟩ : GaussianInt) := by
    change x = (x.re : GaussianInt) * 1 + (x.im : GaussianInt) * ⟨0, 1⟩
    ext <;> simp
  rw [hEq]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩

/-- The normalization morphism `Spec ℤ[i] ⟶ Spec ℤ[n i]` is finite. -/
scoped instance instIsFiniteNormalizationHom (n : ℕ) : IsFinite (normalizationHom n) := by
  rw [normalizationHom, IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

/-- The normalization morphism `Spec ℤ[i] ⟶ Spec ℤ[n i]` is scheme-theoretically dominant. -/
scoped instance instIsSchemeTheoreticallyDominantNormalizationHom (n : ℕ) :
    IsSchemeTheoreticallyDominant (normalizationHom n) := by
  rw [normalizationHom, isSchemeTheoreticallyDominant_SpecMap_iff]
  exact (order n).subtype_injective

/-- The normalization morphism `Spec ℤ[i] ⟶ Spec ℤ[n i]` is surjective. -/
scoped instance instIsSurjectiveNormalizationHom (n : ℕ) : Surjective (normalizationHom n) :=
  surjective_of_isDominant_of_isClosed_range (normalizationHom n)
    ((normalizationHom n).isClosedMap.isClosed_range)

/-- `Spec ℤ[i]` is a normal scheme because `ℤ[i]` is an integrally closed domain. -/
scoped instance isNormalScheme_spec_gaussianInt :
    TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of GaussianInt)) :=
  (TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff (.of GaussianInt)).mpr inferInstance

private noncomputable def orderIntegralClosureAlgEquiv (n : ℕ) [NeZero n] :
    integralClosure (order n) (FractionRing (order n)) ≃ₐ[order n] GaussianInt :=
  let eFrac : FractionRing (order n) ≃ₐ[order n] FractionRing GaussianInt :=
    IsLocalization.algEquiv (nonZeroDivisors (order n)) _ _
  eFrac.mapIntegralClosure.trans
    (IsIntegralClosure.equiv (order n) (integralClosure (order n) (FractionRing GaussianInt))
      (FractionRing GaussianInt) GaussianInt)

/-- The Gaussian order `ℤ[n i]` (`n ≠ 0`) satisfies `TauCeti.Ring.IsN1`. -/
scoped instance instIsN1Order (n : ℕ) [NeZero n] : TauCeti.Ring.IsN1 (order n) :=
  ⟨Module.Finite.equiv (orderIntegralClosureAlgEquiv n).symm.toLinearEquiv⟩

/-- The ring-level conductor ideal `Ring.conductorIdeal ℤ[n i]` equals `(n, n i)` for `n ≠ 0`. -/
theorem conductorIdeal_order_eq (n : ℕ) [NeZero n] :
    _root_.Ring.conductorIdeal (order n) = Ideal.span {(n : order n), gen n} := by
  rw [_root_.Ring.conductorIdeal_def, ← conductor_order_eq n]
  ext a
  rw [TauCeti.Algebra.mem_conductor_iff, TauCeti.Algebra.mem_conductor_iff]
  refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h ((orderIntegralClosureAlgEquiv n).symm b)
    refine ⟨c, ?_⟩
    have hc' := congrArg (orderIntegralClosureAlgEquiv n) hc
    simpa [map_mul] using hc'
  · obtain ⟨c, hc⟩ := h ((orderIntegralClosureAlgEquiv n) b)
    exact ⟨c, (orderIntegralClosureAlgEquiv n).injective (by simpa [map_mul] using hc)⟩

private lemma compl_zeroLocus_conductor_order (n : ℕ) :
    (PrimeSpectrum.zeroLocus (Ideal.span {(n : order n), gen n} : Set (order n)))ᶜ =
      (PrimeSpectrum.basicOpen (n : order n) : Set (PrimeSpectrum (order n))) := by
  ext p
  simp only [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
    SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, not_iff_not]
  constructor
  · intro hle
    exact hle (Ideal.subset_span (Set.mem_insert _ _))
  · intro hn
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact hn
    · have hgen_sq : gen n * gen n = (-(n : order n)) * (n : order n) := by
        apply Subtype.ext
        ext <;> simp
      have hsq : gen n * gen n ∈ p.asIdeal := by
        rw [hgen_sq]
        exact p.asIdeal.mul_mem_left _ hn
      exact (p.isPrime.mem_or_mem hsq).elim id id

/-- The ring-level normal locus `Ring.normalLocus ℤ[n i]` equals `D(n)` for `n ≠ 0`. -/
theorem ringNormalLocus_order_eq (n : ℕ) [NeZero n] :
    _root_.Ring.normalLocus (order n) =
      (PrimeSpectrum.basicOpen (n : order n) : Set (PrimeSpectrum (order n))) := by
  rw [_root_.Ring.normalLocus_eq_compl_zeroLocus_conductorIdeal_of_isDomain (order n),
    conductorIdeal_order_eq n, compl_zeroLocus_conductor_order n]

/-- The scheme-level normal locus `Norm(Spec ℤ[n i])` equals `D(n)` for `n ≠ 0`. -/
theorem normalLocus_spec_order_eq (n : ℕ) [NeZero n] :
    (Spec (.of (order n))).normalLocus = (basicOpen n : Set (Spec (.of (order n)))) := by
  rw [Scheme.normalLocus_Spec, ringNormalLocus_order_eq n]
  rfl

/-- The conductor open locus `(normalizationHom n).conductorOpen` equals `D(n)`. -/
theorem conductorOpen_normalizationHom_eq (n : ℕ) :
    (normalizationHom n).conductorOpen = basicOpen n := by
  apply TopologicalSpace.Opens.ext
  have _ : IsFinite (Spec.map (CommRingCat.ofHom (order n).subtype)) :=
    instIsFiniteNormalizationHom n
  change ((Spec.map (CommRingCat.ofHom (order n).subtype)).conductorOpen :
      Set (Spec (.of (order n)))) =
    (PrimeSpectrum.basicOpen (n : order n) : Set (PrimeSpectrum (order n)))
  rw [coe_conductorOpen_SpecMap (CommRingCat.ofHom (order n).subtype)]
  have hcond :
      (let _ := (CommRingCat.ofHom (order n).subtype).hom.toAlgebra;
        (TauCeti.Algebra.conductor (CommRingCat.of (order n)) (CommRingCat.of GaussianInt) :
          Set (order n))) =
      (Ideal.span {(n : order n), gen n} : Set (order n)) := by
    rw [← conductor_order_eq n]
    ext a
    change a ∈ @TauCeti.Algebra.conductor (order n) GaussianInt _ _
        (order n).subtype.toAlgebra ↔ a ∈ TauCeti.Algebra.conductor (order n) GaussianInt
    rw [@TauCeti.Algebra.mem_conductor_iff (order n) GaussianInt _ _ (order n).subtype.toAlgebra,
      TauCeti.Algebra.mem_conductor_iff]
    rfl
  rw [hcond, compl_zeroLocus_conductor_order n]

/-- The conductor open locus of `normalizationHom n` coincides with `(Spec ℤ[n i]).normalLocus`. -/
theorem coe_conductorOpen_normalizationHom_eq_normalLocus (n : ℕ) [NeZero n] :
    ((normalizationHom n).conductorOpen : Set (Spec (.of (order n)))) =
      (Spec (.of (order n))).normalLocus := by
  rw [conductorOpen_normalizationHom_eq n, normalLocus_spec_order_eq n]

/-- `normalizationHom n : Spec ℤ[i] ⟶ Spec ℤ[n i]` restricts to an isomorphism over `D(n)`. -/
theorem isIso_morphismRestrict_normalizationHom_basicOpen (n : ℕ) :
    IsIso (normalizationHom n ∣_ basicOpen n) := by
  rw [(normalizationHom n).isIso_morphismRestrict_iff_le_conductorOpen,
    conductorOpen_normalizationHom_eq n]

/-- Canonical scheme isomorphism identifying `Spec ℤ[i]` with `(Spec ℤ[n i]).normalization` for
`n ≠ 0`. -/
noncomputable def normalizationIso (n : ℕ) [NeZero n] :
    Spec (.of GaussianInt) ≅ (Spec (.of (order n))).normalization :=
  specNormalizationIso (order n) GaussianInt (FractionRing GaussianInt)

/-- Compatibility of `(normalizationIso n).inv` with `normalizationHom n` and
`(Spec ℤ[n i]).fromNormalization`. -/
@[reassoc (attr := simp)]
theorem normalizationIso_inv_normalizationHom (n : ℕ) [NeZero n] :
    (normalizationIso n).inv ≫ normalizationHom n = (Spec (.of (order n))).fromNormalization :=
  specNormalizationIso_inv_specMap (order n) GaussianInt (FractionRing GaussianInt)

/-- Compatibility of `(normalizationIso n).hom` with `(Spec ℤ[n i]).fromNormalization` and
`normalizationHom n`. -/
@[reassoc (attr := simp)]
theorem normalizationIso_hom_fromNormalization (n : ℕ) [NeZero n] :
    (normalizationIso n).hom ≫ (Spec (.of (order n))).fromNormalization = normalizationHom n :=
  specNormalizationIso_hom_fromNormalization (order n) GaussianInt (FractionRing GaussianInt)

/-- The forward morphism of `normalizationIso n` coincides with the universal normalization lift
`(normalizationHom n).liftNormalization`. -/
theorem normalizationIso_hom_eq_liftNormalization (n : ℕ) [NeZero n] :
    (normalizationIso n).hom = (normalizationHom n).liftNormalization := by
  have _ : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap (order n) GaussianInt))) :=
    inferInstanceAs (IsDominant (normalizationHom n))
  exact specNormalizationIso_hom_eq_liftNormalization (order n) GaussianInt
    (FractionRing GaussianInt)

/-- The canonical universal lift `Spec ℤ[i] ⟶ (Spec ℤ[n i]).normalization` of
`normalizationHom n` is an isomorphism for `n ≠ 0`. -/
theorem isIso_liftNormalization_normalizationHom (n : ℕ) [NeZero n] :
    IsIso (normalizationHom n).liftNormalization := by
  have _ : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap (order n) GaussianInt))) :=
    inferInstanceAs (IsDominant (normalizationHom n))
  exact isIso_liftNormalization_of_isIntegralClosure (order n) GaussianInt
    (FractionRing GaussianInt)

private def liftConductor (n : ℕ) (y : GaussianInt) : order n :=
  ⟨(n : GaussianInt) * y, natCast_mul_mem_order n y⟩

private lemma liftConductor_zero (n : ℕ) : liftConductor n 0 = 0 :=
  Subtype.ext (by simp [liftConductor])

private lemma liftConductor_add (n : ℕ) (x y : GaussianInt) :
    liftConductor n (x + y) = liftConductor n x + liftConductor n y :=
  Subtype.ext (by simp [liftConductor, mul_add])

private lemma liftConductor_one (n : ℕ) : liftConductor n 1 = (n : order n) :=
  Subtype.ext (by change (n : GaussianInt) * 1 = (n : GaussianInt); ring)

private lemma liftConductor_mul (n : ℕ) (x y : GaussianInt) :
    (n : order n) * liftConductor n (x * y) = liftConductor n x * liftConductor n y :=
  Subtype.ext (by
    change (n : GaussianInt) * ((n : GaussianInt) * (x * y)) =
      ((n : GaussianInt) * x) * ((n : GaussianInt) * y)
    ring)

private lemma liftConductor_coe (n : ℕ) (z : order n) :
    liftConductor n z.1 = (n : order n) * z :=
  Subtype.ext rfl

/-- Over every prime `p ∈ Spec ℤ[n i]` outside the conductor locus `V(n)`, the fiber of
`Spec ℤ[i] → Spec ℤ[n i]` over `p` consists of a unique point. -/
theorem unique_fiber_outside (n : ℕ) (p : PrimeSpectrum (order n))
    (hp : (n : order n) ∉ p.asIdeal) :
    ∃! q : PrimeSpectrum GaussianInt, normalizationMap n q = p := by
  let I : Ideal GaussianInt :=
    { carrier := {x : GaussianInt | liftConductor n x ∈ p.asIdeal}
      add_mem' := fun {x y} hx hy ↦ by
        change liftConductor n (x + y) ∈ p.asIdeal
        rw [liftConductor_add]
        exact p.asIdeal.add_mem hx hy
      zero_mem' := by
        change liftConductor n 0 ∈ p.asIdeal
        rw [liftConductor_zero]
        exact p.asIdeal.zero_mem
      smul_mem' := fun c {x} hx ↦ by
        change liftConductor n (c * x) ∈ p.asIdeal
        have hmul : (n : order n) * liftConductor n (c * x) ∈ p.asIdeal := by
          rw [liftConductor_mul]
          exact p.asIdeal.mul_mem_left (liftConductor n c) hx
        exact (p.isPrime.mem_or_mem hmul).resolve_left hp }
  have hI_prime : I.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro h1
      have : liftConductor n 1 ∈ p.asIdeal := (Ideal.eq_top_iff_one I).mp h1
      rw [liftConductor_one] at this
      exact hp this
    · intro x y hxy
      have hmul : liftConductor n x * liftConductor n y ∈ p.asIdeal := by
        rw [← liftConductor_mul]
        exact p.asIdeal.mul_mem_left (n : order n) hxy
      exact p.isPrime.mem_or_mem hmul
  refine ⟨⟨I, hI_prime⟩, ?_, ?_⟩
  · ext z
    simp only [normalizationMap, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    change liftConductor n z.1 ∈ p.asIdeal ↔ z ∈ p.asIdeal
    rw [liftConductor_coe]
    exact ⟨fun h ↦ (p.isPrime.mem_or_mem h).resolve_left hp,
      fun h ↦ p.asIdeal.mul_mem_left (n : order n) h⟩
  · intro q hq
    have hq_eq : q.asIdeal.comap (order n).subtype = p.asIdeal :=
      congrArg PrimeSpectrum.asIdeal hq
    have hnq : (n : GaussianInt) ∉ q.asIdeal := by
      intro hn
      have : (n : order n) ∈ q.asIdeal.comap (order n).subtype := hn
      rw [hq_eq] at this
      exact hp this
    ext x
    change x ∈ q.asIdeal ↔ liftConductor n x ∈ p.asIdeal
    rw [← hq_eq, Ideal.mem_comap]
    change x ∈ q.asIdeal ↔ (n : GaussianInt) * x ∈ q.asIdeal
    exact ⟨fun hx ↦ q.asIdeal.mul_mem_left (n : GaussianInt) hx,
      fun hnx ↦ (q.isPrime.mem_or_mem hnx).resolve_left hnq⟩

/-- The spectrum map `normalizationMap n : Spec ℤ[i] → Spec ℤ[n i]` is surjective. -/
theorem surjective_normalizationMap (n : ℕ) : Function.Surjective (normalizationMap n) :=
  (instIsSurjectiveNormalizationHom n).surj

/-- For every `n > 1`, `Spec ℤ[n i]` is not a normal scheme. -/
theorem not_isNormalScheme_spec_order (n : ℕ) (hn1 : 1 < n) :
    ¬ TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of (order n))) := by
  have _ : NeZero n := ⟨by omega⟩
  intro hnorm
  have hIC : IsIntegrallyClosed (order n) :=
    (TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff (.of (order n))).mp hnorm
  have hcond : _root_.Ring.conductorIdeal (order n) = ⊤ :=
    (_root_.Ring.conductorIdeal_eq_top_iff_isIntegrallyClosed (order n)).mpr hIC
  rw [conductorIdeal_order_eq n] at hcond
  have h1 : (1 : order n) ∈ Ideal.span {(n : order n), gen n} := by
    rw [hcond]
    exact Submodule.mem_top
  have hmem : ∀ a ∈ Ideal.span {(n : order n), gen n},
      (a : GaussianInt) ∈ Ideal.span {(n : GaussianInt)} := by
    intro a ha
    refine Submodule.span_induction (hx := ha) ?_ ?_ ?_ ?_
    · rintro x (rfl | rfl)
      · exact Ideal.mem_span_singleton_self (n : GaussianInt)
      · refine Ideal.mem_span_singleton.mpr ⟨⟨0, 1⟩, ?_⟩
        ext <;> simp
    · exact Ideal.zero_mem _
    · intro x y _ _ hx hy
      exact Ideal.add_mem _ hx hy
    · intro r x _ hx
      exact Ideal.mul_mem_left _ (r : GaussianInt) hx
  rcases Ideal.mem_span_singleton.mp (hmem 1 h1) with ⟨z, hz⟩
  have hre : (1 : ℤ) = (n : ℤ) * z.re := by simpa using congrArg Zsqrtd.re hz
  have hdvd : (n : ℤ) ∣ 1 := ⟨z.re, hre⟩
  have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hdvd
  omega

end IntegralClosureAndConductor

section Order15Example

/-- The singular maximal ideal `p₃ = (3, 15i)` of `ℤ[15i]`. -/
@[expose]
def prime3 : Ideal (order 15) :=
  Ideal.span {(3 : order 15), gen 15}

/-- The singular maximal ideal `p₅ = (5, 15i)` of `ℤ[15i]`. -/
@[expose]
def prime5 : Ideal (order 15) :=
  Ideal.span {(5 : order 15), gen 15}

private def reMod (m : ℕ) (hm : (m : ℤ) ∣ 15) : order 15 →+* ZMod m where
  toFun x := (x.1.re : ZMod m)
  map_one' := by simp
  map_mul' x y := by
    rcases (mem_order_iff 15 x.1).mp x.2 with ⟨kx, hkx⟩
    rcases (mem_order_iff 15 y.1).mp y.2 with ⟨ky, hky⟩
    have hxim : (x.1.im : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hm ⟨kx, hkx⟩)
    have hyim : (y.1.im : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hm ⟨ky, hky⟩)
    have hre : (x * y).1.re = x.1.re * y.1.re - x.1.im * y.1.im := by
      change (x.1 * y.1).re = _
      simp [sub_eq_add_neg]
    change ((x * y).1.re : ZMod m) = (x.1.re : ZMod m) * (y.1.re : ZMod m)
    rw [hre]
    push_cast
    simp [hxim, hyim]
  map_zero' := by simp
  map_add' x y := by
    change ((x.1.re + y.1.re : ℤ) : ZMod m) = (x.1.re : ZMod m) + (y.1.re : ZMod m)
    push_cast
    rfl

private lemma reMod_surjective (m : ℕ) [NeZero m] (hm : (m : ℤ) ∣ 15) :
    Function.Surjective (reMod m hm) := by
  intro z
  refine ⟨⟨⟨z.val, 0⟩, intCast_mem (order 15) z.val⟩, ?_⟩
  change ((z.val : ℤ) : ZMod m) = z
  simp

private lemma ker_reMod_3 : RingHom.ker (reMod 3 (by decide)) = prime3 := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    change (x.1.re : ZMod 3) = 0 at hx
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx with ⟨a, ha⟩
    rcases (mem_order_iff 15 x.1).mp x.2 with ⟨b, hb⟩
    have hEq : x = (a : order 15) * 3 + (b : order 15) * gen 15 := by
      apply Subtype.ext
      change x.1 = (a : GaussianInt) * 3 + (b : GaussianInt) * ⟨0, 15⟩
      ext
      · simp [ha, mul_comm]
      · simp [hb, mul_comm]
    rw [hEq, prime3]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rw [prime3, Ideal.span_le]
    rintro x (rfl | rfl) <;>
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      decide

private lemma ker_reMod_5 : RingHom.ker (reMod 5 (by decide)) = prime5 := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    change (x.1.re : ZMod 5) = 0 at hx
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx with ⟨a, ha⟩
    rcases (mem_order_iff 15 x.1).mp x.2 with ⟨b, hb⟩
    have hEq : x = (a : order 15) * 5 + (b : order 15) * gen 15 := by
      apply Subtype.ext
      change x.1 = (a : GaussianInt) * 5 + (b : GaussianInt) * ⟨0, 15⟩
      ext
      · simp [ha, mul_comm]
      · simp [hb, mul_comm]
    rw [hEq, prime5]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rw [prime5, Ideal.span_le]
    rintro x (rfl | rfl) <;>
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      decide

private noncomputable def quotPrime3Equiv : (order 15 ⧸ prime3) ≃+* ZMod 3 :=
  (Ideal.quotEquivOfEq ker_reMod_3.symm).trans
    (RingHom.quotientKerEquivOfSurjective (reMod_surjective 3 (by decide)))

private noncomputable def quotPrime5Equiv : (order 15 ⧸ prime5) ≃+* ZMod 5 :=
  (Ideal.quotEquivOfEq ker_reMod_5.symm).trans
    (RingHom.quotientKerEquivOfSurjective (reMod_surjective 5 (by decide)))

/-- The residue field `ℤ[15i] / p₃` has cardinality `3`. -/
theorem card_quot_prime3 : Nat.card (order 15 ⧸ prime3) = 3 := by
  rw [Nat.card_congr quotPrime3Equiv.toEquiv, Nat.card_zmod]

/-- The residue field `ℤ[15i] / p₅` has cardinality `5`. -/
theorem card_quot_prime5 : Nat.card (order 15 ⧸ prime5) = 5 := by
  rw [Nat.card_congr quotPrime5Equiv.toEquiv, Nat.card_zmod]

/-- `p₃ = (3, 15i)` is a maximal ideal of `ℤ[15i]`. -/
theorem prime3_isMaximal : prime3.IsMaximal := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact MulEquiv.isField (Field.toIsField (ZMod 3)) quotPrime3Equiv.toMulEquiv

/-- `p₅ = (5, 15i)` is a maximal ideal of `ℤ[15i]`. -/
theorem prime5_isMaximal : prime5.IsMaximal := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact MulEquiv.isField (Field.toIsField (ZMod 5)) quotPrime5Equiv.toMulEquiv

/-- The two singular maximal ideals `p₃` and `p₅` of `ℤ[15i]` are distinct. -/
theorem prime3_ne_prime5 : prime3 ≠ prime5 := by
  intro h
  have hcard : Nat.card (order 15 ⧸ prime3) = Nat.card (order 15 ⧸ prime5) := by rw [h]
  rw [card_quot_prime3, card_quot_prime5] at hcard
  omega

/-- The conductor locus `V(15)` in `Spec ℤ[15i]` consists of `p₃ = (3, 15i)` and `p₅ = (5, 15i)`.
-/
theorem fifteen_mem_iff_prime3_or_prime5 (p : PrimeSpectrum (order 15)) :
    (15 : order 15) ∈ p.asIdeal ↔ p.asIdeal = prime3 ∨ p.asIdeal = prime5 := by
  constructor
  · intro h15
    have hi15_sq : gen 15 * gen 15 = (-15 : order 15) * 15 := Subtype.ext (by decide)
    have hi15 : gen 15 ∈ p.asIdeal := by
      have hmem : gen 15 * gen 15 ∈ p.asIdeal := by
        rw [hi15_sq]
        exact p.asIdeal.mul_mem_left _ h15
      exact (p.isPrime.mem_or_mem hmem).elim id id
    have h35 : (3 : order 15) * 5 = 15 := Subtype.ext (by decide)
    have h3_or_5 : (3 : order 15) ∈ p.asIdeal ∨ (5 : order 15) ∈ p.asIdeal := by
      rw [← h35] at h15
      exact p.isPrime.mem_or_mem h15
    rcases h3_or_5 with h3 | h5
    · left
      have hle : prime3 ≤ p.asIdeal := by
        rw [prime3, Ideal.span_le]
        rintro x (rfl | rfl) <;> assumption
      exact (prime3_isMaximal.eq_of_le p.isPrime.ne_top hle).symm
    · right
      have hle : prime5 ≤ p.asIdeal := by
        rw [prime5, Ideal.span_le]
        rintro x (rfl | rfl) <;> assumption
      exact (prime5_isMaximal.eq_of_le p.isPrime.ne_top hle).symm
  · rintro (hp | hp) <;> rw [hp]
    · have h15 : (15 : order 15) = 5 * 3 := Subtype.ext (by decide)
      rw [h15, prime3]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · have h15 : (15 : order 15) = 3 * 5 := Subtype.ext (by decide)
      rw [h15, prime5]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))

private def phiPlus : GaussianInt →+* ZMod 5 where
  toFun x := (x.re : ZMod 5) + 3 * (x.im : ZMod 5)
  map_one' := by simp
  map_mul' x y := by
    have hre : (x * y).re = x.re * y.re - x.im * y.im := by simp [sub_eq_add_neg]
    have him : (x * y).im = x.re * y.im + x.im * y.re := by simp
    change ((x * y).re : ZMod 5) + 3 * ((x * y).im : ZMod 5) = _
    rw [hre, him]
    push_cast
    have h9 : (3 : ZMod 5) * 3 = -1 := by decide
    linear_combination -(x.im : ZMod 5) * (y.im : ZMod 5) * h9
  map_zero' := by simp
  map_add' x y := by
    change ((x.re + y.re : ℤ) : ZMod 5) + 3 * ((x.im + y.im : ℤ) : ZMod 5) = _
    push_cast
    ring

private def phiMinus : GaussianInt →+* ZMod 5 where
  toFun x := (x.re : ZMod 5) - 3 * (x.im : ZMod 5)
  map_one' := by simp
  map_mul' x y := by
    have hre : (x * y).re = x.re * y.re - x.im * y.im := by simp [sub_eq_add_neg]
    have him : (x * y).im = x.re * y.im + x.im * y.re := by simp
    change ((x * y).re : ZMod 5) - 3 * ((x * y).im : ZMod 5) = _
    rw [hre, him]
    push_cast
    have h9 : (3 : ZMod 5) * 3 = -1 := by decide
    linear_combination -(x.im : ZMod 5) * (y.im : ZMod 5) * h9
  map_zero' := by simp
  map_add' x y := by
    change ((x.re + y.re : ℤ) : ZMod 5) - 3 * ((x.im + y.im : ℤ) : ZMod 5) = _
    push_cast
    ring

private lemma phiPlus_surjective : Function.Surjective phiPlus := fun z ↦
  ⟨⟨z.val, 0⟩, by change ((z.val : ℤ) : ZMod 5) + 3 * (0 : ZMod 5) = z; simp⟩

private lemma phiMinus_surjective : Function.Surjective phiMinus := fun z ↦
  ⟨⟨z.val, 0⟩, by change ((z.val : ℤ) : ZMod 5) - 3 * (0 : ZMod 5) = z; simp⟩

private lemma ker_phiPlus : RingHom.ker phiPlus = Ideal.span {(⟨2, 1⟩ : GaussianInt)} := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hmul : (2 : ZMod 5) * phiPlus x = 0 := by rw [hx, mul_zero]
    have hdiv : ((2 * x.re + x.im : ℤ) : ZMod 5) = 0 := by
      change (2 : ZMod 5) * ((x.re : ZMod 5) + 3 * (x.im : ZMod 5)) = 0 at hmul
      push_cast
      have h6 : (2 : ZMod 5) * 3 = 1 := by decide
      linear_combination hmul - (x.im : ZMod 5) * h6
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdiv with ⟨k, hk⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨k, 2 * k - x.re⟩, ?_⟩
    ext <;> simp
    omega
  · rw [Ideal.span_le]
    rintro x rfl
    rw [SetLike.mem_coe, RingHom.mem_ker]
    decide

private lemma ker_phiMinus : RingHom.ker phiMinus = Ideal.span {(⟨2, -1⟩ : GaussianInt)} := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    have hmul : (2 : ZMod 5) * phiMinus x = 0 := by rw [hx, mul_zero]
    have hdiv : ((2 * x.re - x.im : ℤ) : ZMod 5) = 0 := by
      change (2 : ZMod 5) * ((x.re : ZMod 5) - 3 * (x.im : ZMod 5)) = 0 at hmul
      push_cast
      have h6 : (2 : ZMod 5) * 3 = 1 := by decide
      linear_combination hmul + (x.im : ZMod 5) * h6
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdiv with ⟨k, hk⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨k, x.re - 2 * k⟩, ?_⟩
    ext <;> simp
    omega
  · rw [Ideal.span_le]
    rintro x rfl
    rw [SetLike.mem_coe, RingHom.mem_ker]
    decide

private noncomputable def quotTwoAddIEquiv :
    (GaussianInt ⧸ Ideal.span {(⟨2, 1⟩ : GaussianInt)}) ≃+* ZMod 5 :=
  (Ideal.quotEquivOfEq ker_phiPlus.symm).trans
    (RingHom.quotientKerEquivOfSurjective phiPlus_surjective)

private noncomputable def quotTwoSubIEquiv :
    (GaussianInt ⧸ Ideal.span {(⟨2, -1⟩ : GaussianInt)}) ≃+* ZMod 5 :=
  (Ideal.quotEquivOfEq ker_phiMinus.symm).trans
    (RingHom.quotientKerEquivOfSurjective phiMinus_surjective)

/-- The residue field `ℤ[i] / (2 + i)` has cardinality `5`. -/
theorem card_quot_two_add_i :
    Nat.card (GaussianInt ⧸ Ideal.span {(⟨2, 1⟩ : GaussianInt)}) = 5 := by
  rw [Nat.card_congr quotTwoAddIEquiv.toEquiv, Nat.card_zmod]

/-- The residue field `ℤ[i] / (2 - i)` has cardinality `5`. -/
theorem card_quot_two_sub_i :
    Nat.card (GaussianInt ⧸ Ideal.span {(⟨2, -1⟩ : GaussianInt)}) = 5 := by
  rw [Nat.card_congr quotTwoSubIEquiv.toEquiv, Nat.card_zmod]

/-- The ideal `(2 + i)` of `ℤ[i]` is maximal. -/
theorem span_two_add_i_isMaximal : (Ideal.span {(⟨2, 1⟩ : GaussianInt)}).IsMaximal := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact MulEquiv.isField (Field.toIsField (ZMod 5)) quotTwoAddIEquiv.toMulEquiv

/-- The ideal `(2 - i)` of `ℤ[i]` is maximal. -/
theorem span_two_sub_i_isMaximal : (Ideal.span {(⟨2, -1⟩ : GaussianInt)}).IsMaximal := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact MulEquiv.isField (Field.toIsField (ZMod 5)) quotTwoSubIEquiv.toMulEquiv

/-- The two maximal ideals `(2 + i)` and `(2 - i)` of `ℤ[i]` are distinct. -/
theorem span_two_add_i_ne_span_two_sub_i :
    Ideal.span {(⟨2, 1⟩ : GaussianInt)} ≠ Ideal.span {(⟨2, -1⟩ : GaussianInt)} := by
  intro hEq
  have hmem : (⟨2, -1⟩ : GaussianInt) ∈ Ideal.span {(⟨2, 1⟩ : GaussianInt)} := by
    rw [hEq]
    exact Ideal.mem_span_singleton_self _
  rw [← ker_phiPlus, RingHom.mem_ker] at hmem
  revert hmem
  decide

private def mod3AddHom : GaussianInt →+ ZMod 3 × ZMod 3 where
  toFun x := (x.re, x.im)
  map_zero' := by simp
  map_add' x y := by
    ext <;> (change ((_ + _ : ℤ) : ZMod 3) = _; push_cast; rfl)

private lemma mod3AddHom_surjective : Function.Surjective mod3AddHom := by
  rintro ⟨a, b⟩
  refine ⟨⟨a.val, b.val⟩, ?_⟩
  ext <;> simp [mod3AddHom]

private lemma ker_mod3AddHom :
    AddMonoidHom.ker mod3AddHom = (Ideal.span {(3 : GaussianInt)}).toAddSubgroup := by
  ext x
  simp only [AddMonoidHom.mem_ker, mod3AddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, Submodule.mem_toAddSubgroup,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext <;> simp <;> omega
  · rintro ⟨z, rfl⟩
    exact ⟨⟨z.re, by simp⟩, ⟨z.im, by simp⟩⟩

private noncomputable def quotThreeAddEquiv :
    (GaussianInt ⧸ Ideal.span {(3 : GaussianInt)}) ≃+ ZMod 3 × ZMod 3 :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_mod3AddHom.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective mod3AddHom mod3AddHom_surjective)

/-- The residue field `ℤ[i] / (3)` has cardinality `9`. -/
theorem card_quot_three : Nat.card (GaussianInt ⧸ Ideal.span {(3 : GaussianInt)}) = 9 := by
  rw [Nat.card_congr quotThreeAddEquiv.toEquiv, Nat.card_prod, Nat.card_zmod]

private lemma sq_add_sq_ne_zero_mod3 (a b : ZMod 3) (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  revert a b h
  decide

/-- The ideal `(3)` of `ℤ[i]` is maximal. -/
theorem span_three_isMaximal : (Ideal.span {(3 : GaussianInt)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    rcases Ideal.mem_span_singleton.mp h1 with ⟨z, hz⟩
    have hre : 3 * z.re = 1 := by simpa using congrArg Zsqrtd.re hz.symm
    omega
  · intro I x hle hx3 hxI
    rw [Ideal.mem_span_singleton] at hx3
    have hnot : ¬ ((3 : ℤ) ∣ x.re ∧ (3 : ℤ) ∣ x.im) := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact hx3 ⟨⟨a, b⟩, by ext <;> simp <;> omega⟩
    have hnorm_mod3 : ((x.re ^ 2 + x.im ^ 2 : ℤ) : ZMod 3) ≠ 0 := by
      push_cast
      apply sq_add_sq_ne_zero_mod3
      by_contra hboth
      push Not at hboth
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at hboth
      exact hnot hboth
    have hnot_dvd_norm : ¬ (((3 : ℕ) : ℤ) ∣ x.re ^ 2 + x.im ^ 2) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hnorm_mod3
    have hcoprime : Int.gcd 3 (x.re ^ 2 + x.im ^ 2) = 1 := by
      have hp : Nat.Prime 3 := by decide
      exact hp.coprime_iff_not_dvd.mpr fun hd ↦ hnot_dvd_norm (Int.natCast_dvd.mpr hd)
    have h3I : (3 : GaussianInt) ∈ I := hle (Ideal.mem_span_singleton_self 3)
    have hnormI : (⟨x.re ^ 2 + x.im ^ 2, 0⟩ : GaussianInt) ∈ I := by
      have hEq : (⟨x.re ^ 2 + x.im ^ 2, 0⟩ : GaussianInt) = x * ⟨x.re, -x.im⟩ := by
        ext
        · simp [sq]
        · simp
          ring
      rw [hEq]
      exact I.mul_mem_right _ hxI
    have hbezout : (1 : ℤ) = 3 * Int.gcdA 3 (x.re ^ 2 + x.im ^ 2) +
        (x.re ^ 2 + x.im ^ 2) * Int.gcdB 3 (x.re ^ 2 + x.im ^ 2) := by
      have h := Int.gcd_eq_gcd_ab 3 (x.re ^ 2 + x.im ^ 2)
      rw [hcoprime] at h
      exact h
    have h1 : (1 : GaussianInt) =
        (Int.gcdA 3 (x.re ^ 2 + x.im ^ 2) : GaussianInt) * 3 +
        (Int.gcdB 3 (x.re ^ 2 + x.im ^ 2) : GaussianInt) * ⟨x.re ^ 2 + x.im ^ 2, 0⟩ := by
      ext
      · simp
        linarith
      · simp
    rw [h1]
    exact I.add_mem (I.mul_mem_left _ h3I) (I.mul_mem_left _ hnormI)

/-- The fiber of `Spec ℤ[i] → Spec ℤ[15i]` over `p₃ = (3, 15i)` consists of the single maximal
ideal `(3)` of `ℤ[i]`. -/
theorem fiber_prime3_iff (q : PrimeSpectrum GaussianInt) :
    (normalizationMap 15 q).asIdeal = prime3 ↔ q.asIdeal = Ideal.span {(3 : GaussianInt)} := by
  constructor
  · intro hq
    have h3 : (3 : order 15) ∈ (normalizationMap 15 q).asIdeal := by
      rw [hq, prime3]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have hle : Ideal.span {(3 : GaussianInt)} ≤ q.asIdeal := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact h3
    exact (span_three_isMaximal.eq_of_le q.isPrime.ne_top hle).symm
  · intro hq
    have hle : prime3 ≤ (normalizationMap 15 q).asIdeal := by
      rw [prime3, Ideal.span_le]
      rintro x (rfl | rfl)
      · change (3 : GaussianInt) ∈ q.asIdeal
        rw [hq]
        exact Ideal.mem_span_singleton_self 3
      · change (⟨0, 15⟩ : GaussianInt) ∈ q.asIdeal
        rw [hq, Ideal.mem_span_singleton]
        exact ⟨⟨0, 5⟩, by decide⟩
    exact (prime3_isMaximal.eq_of_le (normalizationMap 15 q).isPrime.ne_top hle).symm

/-- The fiber of `Spec ℤ[i] → Spec ℤ[15i]` over `p₅ = (5, 15i)` consists of the two maximal ideals
`(2 + i)` and `(2 - i)` of `ℤ[i]`. -/
theorem fiber_prime5_iff (q : PrimeSpectrum GaussianInt) :
    (normalizationMap 15 q).asIdeal = prime5 ↔
      q.asIdeal = Ideal.span {(⟨2, 1⟩ : GaussianInt)} ∨
      q.asIdeal = Ideal.span {(⟨2, -1⟩ : GaussianInt)} := by
  constructor
  · intro hq
    have h5 : (5 : order 15) ∈ (normalizationMap 15 q).asIdeal := by
      rw [hq, prime5]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have h5' : (5 : GaussianInt) ∈ q.asIdeal := h5
    have hfac : (5 : GaussianInt) = ⟨2, 1⟩ * ⟨2, -1⟩ := by decide
    rw [hfac] at h5'
    rcases q.isPrime.mem_or_mem h5' with hplus | hminus
    · left
      exact (span_two_add_i_isMaximal.eq_of_le q.isPrime.ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr hplus)).symm
    · right
      exact (span_two_sub_i_isMaximal.eq_of_le q.isPrime.ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr hminus)).symm
  · rintro (hq | hq)
    · have hle : prime5 ≤ (normalizationMap 15 q).asIdeal := by
        rw [prime5, Ideal.span_le]
        rintro x (rfl | rfl)
        · change (5 : GaussianInt) ∈ q.asIdeal
          rw [hq, Ideal.mem_span_singleton]
          exact ⟨⟨2, -1⟩, by decide⟩
        · change (⟨0, 15⟩ : GaussianInt) ∈ q.asIdeal
          rw [hq, Ideal.mem_span_singleton]
          exact ⟨⟨3, 6⟩, by decide⟩
      exact (prime5_isMaximal.eq_of_le (normalizationMap 15 q).isPrime.ne_top hle).symm
    · have hle : prime5 ≤ (normalizationMap 15 q).asIdeal := by
        rw [prime5, Ideal.span_le]
        rintro x (rfl | rfl)
        · change (5 : GaussianInt) ∈ q.asIdeal
          rw [hq, Ideal.mem_span_singleton]
          exact ⟨⟨2, 1⟩, by decide⟩
        · change (⟨0, 15⟩ : GaussianInt) ∈ q.asIdeal
          rw [hq, Ideal.mem_span_singleton]
          exact ⟨⟨-3, 6⟩, by decide⟩
      exact (prime5_isMaximal.eq_of_le (normalizationMap 15 q).isPrime.ne_top hle).symm

/-- There is a unique point of `Spec ℤ[i]` lying over `p₃ = (3, 15i)`, namely `(3)`. -/
theorem existsUnique_fiber_prime3 :
    ∃! q : PrimeSpectrum GaussianInt, (normalizationMap 15 q).asIdeal = prime3 := by
  refine ⟨⟨Ideal.span {(3 : GaussianInt)}, span_three_isMaximal.isPrime⟩,
    (fiber_prime3_iff _).mpr rfl, fun q hq ↦ PrimeSpectrum.ext ((fiber_prime3_iff q).mp hq)⟩

/-- The fiber of `Spec ℤ[i] → Spec ℤ[15i]` over `p₃ = (3, 15i)` has cardinality `1`. -/
theorem fiber_prime3_encard :
    {q : PrimeSpectrum GaussianInt | (normalizationMap 15 q).asIdeal = prime3}.encard = 1 := by
  let q3 : PrimeSpectrum GaussianInt :=
    ⟨Ideal.span {(3 : GaussianInt)}, span_three_isMaximal.isPrime⟩
  have hSet : {q : PrimeSpectrum GaussianInt | (normalizationMap 15 q).asIdeal = prime3} =
      {q3} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [fiber_prime3_iff]
    exact ⟨fun h ↦ PrimeSpectrum.ext h, fun h ↦ congrArg PrimeSpectrum.asIdeal h⟩
  rw [hSet]
  exact Set.encard_singleton q3

/-- The fiber of `Spec ℤ[i] → Spec ℤ[15i]` over `p₅ = (5, 15i)` has cardinality `2`. -/
theorem fiber_prime5_encard :
    {q : PrimeSpectrum GaussianInt | (normalizationMap 15 q).asIdeal = prime5}.encard = 2 := by
  let qPlus : PrimeSpectrum GaussianInt :=
    ⟨Ideal.span {⟨2, 1⟩}, span_two_add_i_isMaximal.isPrime⟩
  let qMinus : PrimeSpectrum GaussianInt :=
    ⟨Ideal.span {⟨2, -1⟩}, span_two_sub_i_isMaximal.isPrime⟩
  have hne : qPlus ≠ qMinus := fun h ↦
    span_two_add_i_ne_span_two_sub_i (congrArg PrimeSpectrum.asIdeal h)
  have hSet : {q : PrimeSpectrum GaussianInt | (normalizationMap 15 q).asIdeal = prime5} =
      {qPlus, qMinus} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [fiber_prime5_iff]
    exact ⟨fun h ↦ h.imp PrimeSpectrum.ext PrimeSpectrum.ext,
      fun h ↦ h.imp (congrArg PrimeSpectrum.asIdeal) (congrArg PrimeSpectrum.asIdeal)⟩
  rw [hSet]
  exact Set.encard_pair hne

/-- `Spec ℤ[15i]` has at least two distinct closed points `p₃` and `p₅`. -/
theorem nontrivial_spec_order15 : Nontrivial ↥(Spec (.of (order 15))) :=
  ⟨⟨prime3, prime3_isMaximal.isPrime⟩, ⟨prime5, prime5_isMaximal.isPrime⟩,
    fun h ↦ prime3_ne_prime5 (congrArg PrimeSpectrum.asIdeal h)⟩

/-- Complete normalization and singular-fiber characterization for `Spec ℤ[15i]`. -/
theorem normalization_spec_order15 :
    IsFractionRing (order 15) (FractionRing GaussianInt) ∧
    IsIntegralClosure GaussianInt (order 15) (FractionRing GaussianInt) ∧
    IsFinite (normalizationHom 15) ∧
    IsSchemeTheoreticallyDominant (normalizationHom 15) ∧
    Function.Surjective (normalizationHom 15) ∧
    IsIso (normalizationHom 15).liftNormalization ∧
    {x : GaussianInt | ∀ y : GaussianInt, x * y ∈ order 15} =
      (Ideal.span {(15 : GaussianInt)} : Set GaussianInt) ∧
    TauCeti.Algebra.conductor (order 15) GaussianInt = Ideal.span {(15 : order 15), gen 15} ∧
    (Spec (.of (order 15))).normalLocus = (basicOpen 15 : Set (Spec (.of (order 15)))) ∧
    IsIso (normalizationHom 15 ∣_ basicOpen 15) ∧
    (∀ p : PrimeSpectrum (order 15), (15 : order 15) ∉ p.asIdeal →
      ∃! q : PrimeSpectrum GaussianInt, normalizationMap 15 q = p) ∧
    (∀ p : PrimeSpectrum (order 15), (15 : order 15) ∈ p.asIdeal ↔
      p.asIdeal = prime3 ∨ p.asIdeal = prime5) ∧
    prime3.IsMaximal ∧
    prime5.IsMaximal ∧
    prime3 ≠ prime5 ∧
    (Ideal.span {(⟨2, 1⟩ : GaussianInt)}).IsMaximal ∧
    (Ideal.span {(⟨2, -1⟩ : GaussianInt)}).IsMaximal ∧
    Ideal.span {(⟨2, 1⟩ : GaussianInt)} ≠ Ideal.span {(⟨2, -1⟩ : GaussianInt)} ∧
    ({q : PrimeSpectrum GaussianInt | (normalizationMap 15 q).asIdeal = prime5}.encard = 2 ∧
      ∀ q : PrimeSpectrum GaussianInt,
        (normalizationMap 15 q).asIdeal = prime5 ↔
          q.asIdeal = Ideal.span {(⟨2, 1⟩ : GaussianInt)} ∨
          q.asIdeal = Ideal.span {(⟨2, -1⟩ : GaussianInt)}) ∧
    Nat.card (order 15 ⧸ prime5) = 5 ∧
    Nat.card (GaussianInt ⧸ Ideal.span {(⟨2, 1⟩ : GaussianInt)}) = 5 ∧
    Nat.card (GaussianInt ⧸ Ideal.span {(⟨2, -1⟩ : GaussianInt)}) = 5 ∧
    (Ideal.span {(3 : GaussianInt)}).IsMaximal ∧
    ({q : PrimeSpectrum GaussianInt | (normalizationMap 15 q).asIdeal = prime3}.encard = 1 ∧
      ∀ q : PrimeSpectrum GaussianInt,
        (normalizationMap 15 q).asIdeal = prime3 ↔ q.asIdeal = Ideal.span {(3 : GaussianInt)}) ∧
    Nat.card (order 15 ⧸ prime3) = 3 ∧
    Nat.card (GaussianInt ⧸ Ideal.span {(3 : GaussianInt)}) = 9 :=
  ⟨inferInstance,
   inferInstance,
   inferInstance,
   inferInstance,
   (instIsSurjectiveNormalizationHom 15).surj,
   isIso_liftNormalization_normalizationHom 15,
   conductor_set_eq 15,
   conductor_order_eq 15,
   normalLocus_spec_order_eq 15,
   isIso_morphismRestrict_normalizationHom_basicOpen 15,
   unique_fiber_outside 15,
   fifteen_mem_iff_prime3_or_prime5,
   prime3_isMaximal,
   prime5_isMaximal,
   prime3_ne_prime5,
   span_two_add_i_isMaximal,
   span_two_sub_i_isMaximal,
   span_two_add_i_ne_span_two_sub_i,
   ⟨fiber_prime5_encard, fiber_prime5_iff⟩,
   card_quot_prime5,
   card_quot_two_add_i,
   card_quot_two_sub_i,
   span_three_isMaximal,
   ⟨fiber_prime3_encard, fiber_prime3_iff⟩,
   card_quot_prime3,
   card_quot_three⟩

end Order15Example

end GaussianOrder

end PaperLib.AlgebraicGeometry.Normalization
