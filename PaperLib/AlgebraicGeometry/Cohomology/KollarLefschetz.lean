/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarDescent
public import Mathlib.Algebra.Field.ULift

import Mathlib.Basic.Countable.Small
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.RingTheory.MvPolynomial.Homogenization

/-!
# Lefschetz Principle for Kollár's Injectivity Theorem

Building on `KollarDescent`, this module proves faithfully flat descent of smoothness, descends
smooth projective schemes with semi-ample line bundles and effective Cartier divisors to countable
subfields via canonical homogeneous ideals, and establishes the Lefschetz principle reducing
Kollár's injectivity theorem over arbitrary characteristic-zero fields to `ℂ` (and `ULift.{u} ℂ`).

## Main declarations

* `AlgebraicGeometry.Kollar.smoothOfRelativeDimension_of_pullback_isPullback`: faithfully flat
  descent of `SmoothOfRelativeDimension d` along field extensions.
* `AlgebraicGeometry.Kollar.exists_countable_descent_of_isProjectiveOver`: descent of smooth
  projective schemes, semi-ample line bundles, and effective Cartier divisors to a countable
  subfield `K₀ ⊆ k`.
* `AlgebraicGeometry.Kollar.kollar_injectivity_of_universalField`: abstract Lefschetz principle
  over any universal field `C` into which all countable characteristic-zero fields embed.
* `AlgebraicGeometry.Kollar.kollar_injectivity_of_complex` and
  `AlgebraicGeometry.Kollar.kollar_injectivity_of_uliftComplex`: Lefschetz principle reductions
  from arbitrary characteristic-zero fields to `ℂ` and `ULift.{u} ℂ`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor cohomologyMap
  cohomologyZeroEquiv)
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Kollar

/-! ### Section 1: Faithfully Flat Descent of Smoothness -/

section SmoothDescent

/-- On an open `V` of a `K`-scheme `Z`, the base-ring algebra map `K →+* Γ(Z, V)` factors through
`(Z ↘ Spec K).appLE ⊤ V` and `(Scheme.ΓSpecIso (.of K)).inv`. -/
private lemma algebraMap_baseRing_eq_appLE (K : Type u) [Field K] {Z : Scheme.{u}}
    [Scheme.Over Z (Spec (.of K))] (V : Z.Opens) (eV : V ≤ (Z ↘ Spec (.of K)) ⁻¹ᵁ ⊤) :
    let _ : Algebra K Γ(Z, V) := ((Z.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
    algebraMap K Γ(Z, V) =
      ((Z ↘ Spec (.of K)).appLE ⊤ V eV).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom :=
  RingHom.ext fun r ↦ ConcreteCategory.congr_hom
    (Scheme.baseRingToStructurePresheaf_app_eq_appLE K Z V) r

/-- Faithfully flat descent of `SmoothOfRelativeDimension d` along a field extension `K₁ →+* K₂`. -/
theorem smoothOfRelativeDimension_of_pullback_isPullback {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [Algebra K₁ K₂] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K₁))] [Scheme.Over Y (Spec (.of K₂))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of K₂)) (X ↘ Spec (.of K₁))
      (Spec.map (CommRingCat.ofHom (algebraMap K₁ K₂))))
    (d : ℕ) [SmoothOfRelativeDimension d (Y ↘ Spec (.of K₂))] :
    SmoothOfRelativeDimension d (X ↘ Spec (.of K₁)) := by
  have _ : Smooth (Y ↘ Spec (.of K₂)) := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of K₂))
  have _ : Flat (Spec.map (CommRingCat.ofHom (algebraMap K₁ K₂))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hsurj : Surjective g :=
    MorphismProperty.of_isPullback H.flip ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  have _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have hSmoothX : Smooth (X ↘ Spec (.of K₁)) := by
    refine HasRingHomProperty.of_source_openCover (P := @Smooth) X.affineCover fun i ↦ ?_
    let U : X.affineOpens := ⟨(X.affineCover.f i).opensRange, isAffineOpen_opensRange _⟩
    let _ : Algebra K₁ Γ(X, U.1) := ((X.baseRingToStructurePresheaf K₁).app (op U.1)).hom.toAlgebra
    let _ : Algebra K₂ Γ(Y, g ⁻¹ᵁ U.1) :=
      ((Y.baseRingToStructurePresheaf K₂).app (op (g ⁻¹ᵁ U.1))).hom.toAlgebra
    let _ : Algebra Γ(X, U.1) Γ(Y, g ⁻¹ᵁ U.1) := (g.app U.1).hom.toAlgebra
    let _ : Algebra K₁ Γ(Y, g ⁻¹ᵁ U.1) :=
      ((g.app U.1).hom.comp (algebraMap K₁ Γ(X, U.1))).toAlgebra
    have _ : IsScalarTower K₁ Γ(X, U.1) Γ(Y, g ⁻¹ᵁ U.1) := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower K₁ K₂ Γ(Y, g ⁻¹ᵁ U.1) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ baseRingToStructurePresheaf_comp_app H.w U.1 r
    have _ : Algebra.IsPushout K₁ K₂ Γ(X, U.1) Γ(Y, g ⁻¹ᵁ U.1) :=
      CommRingCat.isPushout_iff_isPushout.mp
        (Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen H U.2)
    have hSmY : Algebra.Smooth K₂ Γ(Y, g ⁻¹ᵁ U.1) := RingHom.smooth_algebraMap.mp <|
      (algebraMap_baseRing_eq_appLE K₂ (g ⁻¹ᵁ U.1) le_top).symm ▸ RingHom.Smooth.respectsIso.2
        ((Y ↘ Spec (.of K₂)).appLE ⊤ (g ⁻¹ᵁ U.1) le_top).hom
        (Scheme.ΓSpecIso (.of K₂)).symm.commRingCatIsoToRingEquiv
        (HasRingHomProperty.appLE (P := @Smooth) (Y ↘ Spec (.of K₂)) inferInstance
          ⟨⊤, isAffineOpen_top (Spec (.of K₂))⟩ ⟨g ⁻¹ᵁ U.1, U.2.preimage g⟩ le_top)
    have _ : Algebra.Smooth K₂ (K₂ ⊗[K₁] Γ(X, U.1)) :=
      Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv K₁ K₂ Γ(X, U.1) Γ(Y, g ⁻¹ᵁ U.1)).symm
    have _ : Algebra.Smooth K₁ Γ(X, U.1) :=
      Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K₂
    let _ : Algebra K₁ Γ(X.affineCover.X i, ⊤) :=
      ((X.affineCover.f i ≫ (X ↘ Spec (.of K₁))).appTop.hom.comp
        (Scheme.ΓSpecIso (.of K₁)).inv.hom).toAlgebra
    let eIso : Γ(X, U.1) ≅ Γ(X.affineCover.X i, ⊤) :=
      U.1.topIso.symm ≪≫ Scheme.Γ.mapIso (X.affineCover.f i).isoOpensRange.op
    let e : Γ(X, U.1) ≃ₐ[K₁] Γ(X.affineCover.X i, ⊤) :=
      { toRingEquiv := eIso.commRingCatIsoToRingEquiv
        commutes' := fun r ↦ by
          have h1 := ConcreteCategory.congr_hom
            (Scheme.baseRingToStructurePresheaf_app_eq_appLE K₁ X U.1) r
          have h2 : (X ↘ Spec (.of K₁)).appLE ⊤ U.1
              (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) ≫ eIso.hom =
              (X.affineCover.f i ≫ (X ↘ Spec (.of K₁))).appTop := by
            rw [← Scheme.Hom.isoOpensRange_hom_ι (X.affineCover.f i), Category.assoc,
              Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
              show eIso.hom = U.1.topIso.inv ≫ (X.affineCover.f i).isoOpensRange.hom.appTop from
                rfl, ← Category.assoc]
            congr 1
            simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, Scheme.Opens.topIso,
              Scheme.Opens.ι_app, Category.assoc]
            congr 1; change X.presheaf.map _ ≫ X.presheaf.map _ = X.presheaf.map _
            rw [← Functor.map_comp]; congr 1
          change eIso.hom (((X.baseRingToStructurePresheaf K₁).app (op U.1)) r) =
            (X.affineCover.f i ≫ (X ↘ Spec (.of K₁))).appTop ((Scheme.ΓSpecIso (.of K₁)).inv r)
          rw [h1, CommRingCat.comp_apply, ← CommRingCat.comp_apply, h2] }
    have hSmI := RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_equiv e)
    convert RingHom.Smooth.respectsIso.2 (algebraMap K₁ Γ(X.affineCover.X i, ⊤))
      (Scheme.ΓSpecIso (.of K₁)).commRingCatIsoToRingEquiv hSmI using 1
    ext r
    change (X.affineCover.f i ≫ (X ↘ Spec (.of K₁))).appTop r =
      (X.affineCover.f i ≫ (X ↘ Spec (.of K₁))).appTop
        (((Scheme.ΓSpecIso (.of K₁)).hom ≫ (Scheme.ΓSpecIso (.of K₁)).inv) r)
    rw [(Scheme.ΓSpecIso (.of K₁)).hom_inv_id]; rfl
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U₀, hU₀, V, hV, hxV, eUV, hStd⟩ := Smooth.exists_isStandardSmooth (X ↘ Spec (.of K₁)) x
  obtain ⟨y, hy⟩ := hsurj.surj x
  have hyV : y ∈ g ⁻¹ᵁ V := by simpa [hy] using hxV
  obtain ⟨U₁, hU₁, W, hW, hyW, eW₁, hStdW⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d)
      (f := Y ↘ Spec (.of K₂)) y
  obtain ⟨_, ⟨W', hW'aff, rfl⟩, hyW', hW'le⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (⟨hyW, hyV⟩ : y ∈ W ⊓ (g ⁻¹ᵁ V))
      (W ⊓ (g ⁻¹ᵁ V)).isOpen
  have hW'W : W' ≤ W := le_trans hW'le inf_le_left
  have hW'gV : W' ≤ g ⁻¹ᵁ V := le_trans hW'le inf_le_right
  have hU₀_top : U₀ = ⊤ := eq_top_iff.mpr fun p _ ↦
    Subsingleton.elim p ((X ↘ Spec (.of K₁)) x) ▸ eUV hxV
  have hU₁_top : U₁ = ⊤ := eq_top_iff.mpr fun p _ ↦
    Subsingleton.elim p ((Y ↘ Spec (.of K₂)) y) ▸ eW₁ hyW
  subst hU₀_top; subst hU₁_top
  refine ⟨⊤, hU₀, V, hV, hxV, eUV, ?_⟩
  let _ : Algebra K₁ Γ(X, V) := ((X.baseRingToStructurePresheaf K₁).app (op V)).hom.toAlgebra
  let _ : Algebra K₂ Γ(Y, W) := ((Y.baseRingToStructurePresheaf K₂).app (op W)).hom.toAlgebra
  let _ : Algebra K₂ Γ(Y, W') := ((Y.baseRingToStructurePresheaf K₂).app (op W')).hom.toAlgebra
  let _ : Algebra Γ(X, V) Γ(Y, W') := (g.appLE V W' hW'gV).hom.toAlgebra
  let _ : Algebra Γ(Y, W) Γ(Y, W') := (Y.presheaf.map (homOfLE hW'W).op).hom.toAlgebra
  have _ : Algebra.IsStandardSmooth K₁ Γ(X, V) := RingHom.isStandardSmooth_algebraMap.mp <|
    (algebraMap_baseRing_eq_appLE K₁ V eUV).symm ▸ RingHom.isStandardSmooth_respectsIso.2
      ((X ↘ Spec (.of K₁)).appLE ⊤ V eUV).hom
      (Scheme.ΓSpecIso (.of K₁)).symm.commRingCatIsoToRingEquiv hStd
  have _ : Algebra.IsStandardSmoothOfRelativeDimension d K₂ Γ(Y, W) :=
    show RingHom.IsStandardSmoothOfRelativeDimension d (algebraMap K₂ Γ(Y, W)) from
      (algebraMap_baseRing_eq_appLE K₂ W eW₁).symm ▸
        (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).2
          ((Y ↘ Spec (.of K₂)).appLE ⊤ W eW₁).hom
          (Scheme.ΓSpecIso (.of K₂)).symm.commRingCatIsoToRingEquiv hStdW
  have _ := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d (R := K₂) (S := Γ(Y, W))
  have _ : Nontrivial Γ(X, V) := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨hV.isoSpec.hom ⟨x, hxV⟩⟩
  have _ : Nontrivial Γ(Y, W) := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨hW.isoSpec.hom ⟨y, hyW⟩⟩
  have _ : Nontrivial Γ(Y, W') :=
    PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨hW'aff.isoSpec.hom ⟨y, hyW'⟩⟩
  have hrankX : Module.rank Γ(X, V) Ω[Γ(X, V) ⁄ K₁] = (d : Cardinal) := by
    let _ : Module Γ(Y, W) Γ(Y.relativeDifferentials K₂, W') :=
      Module.compHom _ (Y.presheaf.map (homOfLE hW'W).op).hom
    have _ : IsScalarTower Γ(Y, W) Γ(Y, W') Γ(Y.relativeDifferentials K₂, W') :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have eRestW := (Scheme.Modules.isBaseChange_sectionsRestrictionLinearMap
      (Y.relativeDifferentials K₂) hW hW'aff hW'W (fun _ ↦ rfl)).equiv
    have eRestV : Γ(Y, W') ⊗[Γ(X, V)] Γ(X.relativeDifferentials K₁, V) ≃ₗ[Γ(Y, W')]
        Γ(Y.relativeDifferentials K₂, W') := by
      let _ : Algebra Γ(X, V) Γ(Y, g ⁻¹ᵁ V) := (g.app V).hom.toAlgebra
      let eBC : Γ((Scheme.Modules.pullback g).obj (X.relativeDifferentials K₁), g ⁻¹ᵁ V)
          ≃ₗ[Γ(Y, g ⁻¹ᵁ V)] Γ(Y.relativeDifferentials K₂, g ⁻¹ᵁ V) :=
        { toLinearMap := ((baseChangeRelativeDifferentialsIso H).hom.val.app (op (g ⁻¹ᵁ V))).hom
          invFun := ((baseChangeRelativeDifferentialsIso H).inv.val.app (op (g ⁻¹ᵁ V))).hom
          left_inv := fun z ↦ congrArg (fun φ ↦ (φ.val.app (op (g ⁻¹ᵁ V))).hom z)
            (baseChangeRelativeDifferentialsIso H).hom_inv_id
          right_inv := fun z ↦ congrArg (fun φ ↦ (φ.val.app (op (g ⁻¹ᵁ V))).hom z)
            (baseChangeRelativeDifferentialsIso H).inv_hom_id }
      let _ : Algebra Γ(Y, g ⁻¹ᵁ V) Γ(Y, W') := (Y.presheaf.map (homOfLE hW'gV).op).hom.toAlgebra
      let _ : Module Γ(Y, g ⁻¹ᵁ V) Γ(Y.relativeDifferentials K₂, W') :=
        Module.compHom _ (Y.presheaf.map (homOfLE hW'gV).op).hom
      have _ : IsScalarTower Γ(Y, g ⁻¹ᵁ V) Γ(Y, W') Γ(Y.relativeDifferentials K₂, W') :=
        IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      have _ : IsScalarTower Γ(X, V) Γ(Y, g ⁻¹ᵁ V) Γ(Y, W') :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      exact (TensorProduct.AlgebraTensorModule.cancelBaseChange Γ(X, V) Γ(Y, g ⁻¹ᵁ V) Γ(Y, W')
        Γ(Y, W') Γ(X.relativeDifferentials K₁, V)).symm ≪≫ₗ
        (LinearEquiv.baseChange Γ(Y, g ⁻¹ᵁ V) Γ(Y, W') _ _
          (g.pullbackSectionsEquiv (X.relativeDifferentials K₁) hV (hV.preimage g) ≪≫ₗ eBC)) ≪≫ₗ
        (Scheme.Modules.isBaseChange_sectionsRestrictionLinearMap
          (Y.relativeDifferentials K₂) (hV.preimage g) hW'aff hW'gV (fun _ ↦ rfl)).equiv
    have h1 := ((LinearEquiv.baseChange Γ(X, V) Γ(Y, W') _ _
      (relativeDifferentialsSectionsEquiv K₁ X ⟨V, hV⟩) ≪≫ₗ eRestV) ≪≫ₗ
      (relativeDifferentialsSectionsEquiv K₂ Y ⟨W', hW'aff⟩).symm).rank_eq
    have h2 := ((LinearEquiv.baseChange Γ(Y, W) Γ(Y, W') _ _
      (relativeDifferentialsSectionsEquiv K₂ Y ⟨W, hW⟩) ≪≫ₗ eRestW) ≪≫ₗ
      (relativeDifferentialsSectionsEquiv K₂ Y ⟨W', hW'aff⟩).symm).rank_eq
    have _ : Module.Free Γ(X, V) Ω[Γ(X, V) ⁄ K₁] := inferInstance
    have _ : Module.Free Γ(Y, W) Ω[Γ(Y, W) ⁄ K₂] := inferInstance
    have hrx := Module.rank_baseChange (R := Γ(Y, W')) (S := Γ(X, V)) (M' := Ω[Γ(X, V) ⁄ K₁])
    have hrw := Module.rank_baseChange (R := Γ(Y, W')) (S := Γ(Y, W)) (M' := Ω[Γ(Y, W) ⁄ K₂])
    simp only [Cardinal.lift_id] at hrx hrw
    rw [← hrx, h1, ← h2, hrw]
    exact Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d
  convert (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).2
    (algebraMap K₁ Γ(X, V)) (Scheme.ΓSpecIso (.of K₁)).commRingCatIsoToRingEquiv
    ((Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth d).mpr hrankX) using 1
  ext r
  have h1 := ConcreteCategory.congr_hom (Scheme.baseRingToStructurePresheaf_app_eq_appLE K₁ X V)
    ((Scheme.ΓSpecIso (.of K₁)).hom r)
  change ((X ↘ Spec (.of K₁)).appLE ⊤ V eUV) r =
    ((X.baseRingToStructurePresheaf K₁).app (op V)) ((Scheme.ΓSpecIso (.of K₁)).hom r)
  rw [h1]
  exact congrArg _ (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K₁)).hom_inv_id r).symm

end SmoothDescent

/-! ### Section 2: Homogeneous Ideal Presentation and Countable-Subfield Descent -/

section CountableDescent

attribute [local instance] MvPolynomial.gradedAlgebra

/-- One step of closing a finite subset of a field under negation, inversion, addition, and
multiplication. -/
private def subfieldGenStep {k : Type u} [Field k] [DecidableEq k] (T : Finset k) : Finset k :=
  T ∪ T.image (-·) ∪ T.image (·⁻¹) ∪ (T ×ˢ T).image (fun p ↦ p.1 + p.2) ∪
    (T ×ˢ T).image (fun p ↦ p.1 * p.2)

/-- The `n`-th finite stage in generating the subfield `Subfield.closure (S : Set k)`. -/
private def subfieldGenApprox {k : Type u} [Field k] [DecidableEq k] (S : Finset k) :
    ℕ → Finset k
  | 0 => S ∪ {0, 1}
  | n + 1 => subfieldGenStep (subfieldGenApprox S n)

private lemma subfieldGenApprox_mono {k : Type u} [Field k] [DecidableEq k] (S : Finset k)
    {m n : ℕ} (hle : m ≤ n) : subfieldGenApprox S m ⊆ subfieldGenApprox S n := by
  induction hle with
  | refl => exact Finset.Subset.rfl
  | @step n _ ih =>
    refine ih.trans fun x hx ↦ ?_
    change x ∈ subfieldGenStep (subfieldGenApprox S n)
    simp only [subfieldGenStep, Finset.mem_union, hx, true_or]

/-- The subfield generated by a finite subset of a field is countable. -/
private lemma countable_subfield_closure_finset {k : Type u} [Field k] (S : Finset k) :
    Countable (Subfield.closure (S : Set k)) := by
  classical
  let A : ℕ → Finset k := subfieldGenApprox S
  let U : Set k := ⋃ n : ℕ, SetLike.coe (A n)
  let F : Subfield k :=
    { carrier := U
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Finset.mem_coe.mpr (by
        simp [A, subfieldGenApprox])⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Finset.mem_coe.mpr (by
        simp [A, subfieldGenApprox])⟩
      neg_mem' := by
        rintro x hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        refine Set.mem_iUnion.mpr ⟨n + 1, Finset.mem_coe.mpr ?_⟩
        change -x ∈ subfieldGenStep (A n)
        simp only [subfieldGenStep, Finset.mem_union, Finset.mem_image]
        left; left; left; right; exact ⟨x, Finset.mem_coe.mp hn, rfl⟩
      inv_mem' := by
        rintro x hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        refine Set.mem_iUnion.mpr ⟨n + 1, Finset.mem_coe.mpr ?_⟩
        change x⁻¹ ∈ subfieldGenStep (A n)
        simp only [subfieldGenStep, Finset.mem_union, Finset.mem_image]
        left; left; right; exact ⟨x, Finset.mem_coe.mp hn, rfl⟩
      add_mem' := by
        rintro x y hx hy
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Finset.mem_coe.mpr ?_⟩
        change x + y ∈ subfieldGenStep (A (max m n))
        simp only [subfieldGenStep, Finset.mem_union, Finset.mem_image, Finset.mem_product]
        left; right
        exact ⟨(x, y),
          ⟨subfieldGenApprox_mono S (le_max_left m n) (Finset.mem_coe.mp hm),
            subfieldGenApprox_mono S (le_max_right m n) (Finset.mem_coe.mp hn)⟩, rfl⟩
      mul_mem' := by
        rintro x y hx hy
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Finset.mem_coe.mpr ?_⟩
        change x * y ∈ subfieldGenStep (A (max m n))
        simp only [subfieldGenStep, Finset.mem_union, Finset.mem_image, Finset.mem_product]
        right
        exact ⟨(x, y),
          ⟨subfieldGenApprox_mono S (le_max_left m n) (Finset.mem_coe.mp hm),
            subfieldGenApprox_mono S (le_max_right m n) (Finset.mem_coe.mp hn)⟩, rfl⟩ }
  have hle : Subfield.closure (S : Set k) ≤ F :=
    Subfield.closure_le.mpr fun x hx ↦
      Set.mem_iUnion.mpr ⟨0, Finset.mem_coe.mpr (by
        simp [A, subfieldGenApprox, Finset.mem_coe.mp hx])⟩
  exact ((Set.countable_iUnion fun n ↦ (A n).countable_toSet).mono hle).to_subtype

/-- Graded ring homomorphism `K₁[X]/H₀ →+*ᵍ K₂[X]/H` induced by `φ : K₁ →+* K₂` whenever
`H₀.map (MvPolynomial.map φ) ≤ H`. -/
private def quotientGradedHom {K₁ K₂ : Type u} [CommRing K₁] [CommRing K₂] {n : ℕ}
    (φ : K₁ →+* K₂)
    (H₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K₁))
    (H : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K₂))
    (hle : H₀.toIdeal.map (MvPolynomial.map φ) ≤ H.toIdeal) :
    H₀.quotientGrading →+*ᵍ H.quotientGrading where
  toRingHom := Ideal.Quotient.lift H₀.toIdeal ((Ideal.Quotient.mk H.toIdeal).comp
      (MvPolynomial.map φ)) fun p hp ↦ by
    simpa [Ideal.Quotient.eq_zero_iff_mem] using hle (Ideal.mem_map_of_mem _ hp)
  map_mem := by
    intro d x hx
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ H.toIdeal (hp.map φ)

/-- Graded quotient factor map `K[X]/H₁ →+*ᵍ K[X]/H₂` for `H₁ ≤ H₂`, sending `mk p` to `mk p`
definitionally. -/
private def quotientFactorGradedHom {K : Type u} [CommRing K] {n : ℕ}
    {H₁ H₂ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)}
    (hle : H₁ ≤ H₂) : H₁.quotientGrading →+*ᵍ H₂.quotientGrading where
  toRingHom := Ideal.Quotient.factor hle
  map_mem := by
    intro d x hx
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ H₂.toIdeal hp

/-- **Base change for projective quotients**: if `H = H₀.map (MvPolynomial.map φ)` for a ring
homomorphism `φ : K₁ →+* K₂`, then `Proj H.quotientGrading ⟶ Proj H₀.quotientGrading` sits in a
Cartesian base-change square over `Spec K₂ ⟶ Spec K₁`. -/
private lemma isPullback_projQuotient_of_map {K₁ K₂ : Type u} [CommRing K₁] [CommRing K₂]
    [Algebra K₁ K₂] {n : ℕ}
    (H₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K₁))
    (H : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K₂))
    (heq : H₀.toIdeal.map (MvPolynomial.map (algebraMap K₁ K₂)) = H.toIdeal) :
    let f := quotientGradedHom (algebraMap K₁ K₂) H₀ H heq.le
    ∃ hf : HomogeneousIdeal.irrelevant H.quotientGrading ≤
        (HomogeneousIdeal.irrelevant H₀.quotientGrading).map f,
      IsPullback (Proj.map f hf) (Proj H.quotientGrading ↘ Spec (.of K₂))
        (Proj H₀.quotientGrading ↘ Spec (.of K₁))
        (Spec.map (CommRingCat.ofHom (algebraMap K₁ K₂))) := by
  let f := quotientGradedHom (algebraMap K₁ K₂) H₀ H heq.le
  let A := MvPolynomial (Fin (n + 1)) K₁ ⧸ H₀.toIdeal
  let B := MvPolynomial (Fin (n + 1)) K₂ ⧸ H.toIdeal
  let _ : Algebra K₁ (MvPolynomial (Fin (n + 1)) K₂) :=
    (MvPolynomial.C.comp (algebraMap K₁ K₂)).toAlgebra
  have _ : IsScalarTower K₁ K₂ (MvPolynomial (Fin (n + 1)) K₂) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K₁ K₂ B := inferInstance
  have hfR : ∀ r : K₁, f (algebraMap K₁ A r) = algebraMap K₁ B r := fun r ↦ by
    change Ideal.Quotient.mk H.toIdeal (MvPolynomial.map (algebraMap K₁ K₂) (MvPolynomial.C r)) = _
    rw [MvPolynomial.map_C]; rfl
  let fAlg : A →ₐ[K₁] B := AlgHom.mk f.toRingHom hfR
  let fwd : K₂ ⊗[K₁] A →ₐ[K₂] B := Algebra.TensorProduct.lift (Algebra.ofId K₂ B) fAlg
    fun _ _ ↦ Commute.all _ _
  let bwdPoly : MvPolynomial (Fin (n + 1)) K₂ →ₐ[K₂] K₂ ⊗[K₁] A :=
    MvPolynomial.aeval fun i ↦ (1 : K₂) ⊗ₜ[K₁] Ideal.Quotient.mk H₀.toIdeal (MvPolynomial.X i)
  have hbwd_ker : ∀ p ∈ H.toIdeal, bwdPoly p = 0 := by
    rw [← heq]
    intro p hp
    refine Submodule.span_induction ?_ (map_zero _) (fun x y _ _ hx hy ↦ by simp [hx, hy])
      (fun r x _ hx ↦ by rw [smul_eq_mul, map_mul, hx]; exact mul_zero (bwdPoly r)) hp
    rintro _ ⟨q, hq, rfl⟩
    have hcomp : bwdPoly.toRingHom.comp (MvPolynomial.map (algebraMap K₁ K₂)) =
        (Algebra.TensorProduct.includeRight (R := K₁) (A := K₂) (B := A)).toRingHom.comp
          (Ideal.Quotient.mk H₀.toIdeal) := by
      ext r
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.map_C]
        change bwdPoly (MvPolynomial.C (algebraMap K₁ K₂ r)) =
          (1 : K₂) ⊗ₜ[K₁] Ideal.Quotient.mk H₀.toIdeal (MvPolynomial.C r)
        have h1 : algebraMap K₁ K₂ r = r • (1 : K₂) := Algebra.algebraMap_eq_smul_one r
        rw [show bwdPoly (MvPolynomial.C (algebraMap K₁ K₂ r)) =
            algebraMap K₂ (K₂ ⊗[K₁] A) (algebraMap K₁ K₂ r) from MvPolynomial.aeval_C _ _,
          Algebra.TensorProduct.algebraMap_apply, h1]
        change (r • (1 : K₂)) ⊗ₜ[K₁] (1 : A) =
          (1 : K₂) ⊗ₜ[K₁] Ideal.Quotient.mk H₀.toIdeal (MvPolynomial.C r)
        rw [TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
        rfl
      · simp [bwdPoly]
    change (bwdPoly.toRingHom.comp (MvPolynomial.map (algebraMap K₁ K₂))) q = 0
    rw [hcomp, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
  let bwd : B →ₐ[K₂] K₂ ⊗[K₁] A := Ideal.Quotient.liftₐ H.toIdeal bwdPoly hbwd_ker
  let e : K₂ ⊗[K₁] A ≃ₐ[K₂] B := AlgEquiv.ofAlgHom fwd bwd
    (Ideal.Quotient.algHom_ext K₂ <| MvPolynomial.algHom_ext fun i ↦ by
      change fwd (bwdPoly (MvPolynomial.X i)) = Ideal.Quotient.mk H.toIdeal (MvPolynomial.X i)
      simp only [fwd, bwdPoly, MvPolynomial.aeval_X, Algebra.TensorProduct.lift_tmul, map_one,
        one_mul, fAlg, AlgHom.coe_mk, f, quotientGradedHom]
      exact (Ideal.Quotient.lift_mk H₀.toIdeal _ _).trans (by simp))
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _) <|
      Ideal.Quotient.algHom_ext K₁ <| MvPolynomial.algHom_ext fun i ↦ by
        change bwd (fwd ((1 : K₂) ⊗ₜ[K₁] Ideal.Quotient.mk H₀.toIdeal (MvPolynomial.X i))) =
          (1 : K₂) ⊗ₜ[K₁] Ideal.Quotient.mk H₀.toIdeal (MvPolynomial.X i)
        simp only [fwd, Algebra.TensorProduct.lift_tmul, map_one, one_mul, fAlg, AlgHom.coe_mk,
          f, quotientGradedHom]
        rw [show Ideal.Quotient.lift H₀.toIdeal _ _
              (Ideal.Quotient.mk H₀.toIdeal (MvPolynomial.X i)) =
            Ideal.Quotient.mk H.toIdeal (MvPolynomial.X i) from
          (Ideal.Quotient.lift_mk H₀.toIdeal _ _).trans (by simp)]
        exact (Ideal.Quotient.liftₐ_apply H.toIdeal bwdPoly hbwd_ker _).trans
          (MvPolynomial.aeval_X _ _))
  have hbc : IsBaseChange K₂ fAlg.toLinearMap :=
    IsBaseChange.of_equiv e.toLinearEquiv fun x ↦ by simp [e, fwd]
  refine ⟨HomogeneousIdeal.irrelevant_le_map_of_isBaseChange H₀.quotientGrading f hfR hbc, ?_⟩
  rw [H.over_proj_quotientGrading, H₀.over_proj_quotientGrading]
  exact Proj.isPullback_map_of_isBaseChange H₀.quotientGrading f hfR hbc

/-- Closed immersion `Proj H₂.quotientGrading ⟶ Proj H₁.quotientGrading` for `H₁ ≤ H₂`. -/
private def projQuotientInclusion {K : Type u} [CommRing K] {n : ℕ}
    {H₁ H₂ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)}
    (hle : H₁ ≤ H₂) : Proj H₂.quotientGrading ⟶ Proj H₁.quotientGrading :=
  Proj.map (quotientFactorGradedHom hle)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ fun y ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk H₁.toIdeal p, rfl⟩)

private lemma isClosedImmersion_projQuotientInclusion {K : Type u} [CommRing K] {n : ℕ}
    {H₁ H₂ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)}
    (hle : H₁ ≤ H₂) : IsClosedImmersion (projQuotientInclusion hle) :=
  Proj.isClosedImmersion_map _ _ fun y ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk H₁.toIdeal p, rfl⟩

private lemma projQuotientInclusion_over {K : Type u} [CommRing K] {n : ℕ}
    {H₁ H₂ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)}
    (hle : H₁ ≤ H₂) :
    projQuotientInclusion hle ≫ (Proj H₁.quotientGrading ↘ Spec (.of K)) =
      (Proj H₂.quotientGrading ↘ Spec (.of K)) := by
  rw [H₁.over_proj_quotientGrading, H₂.over_proj_quotientGrading, projQuotientInclusion]
  exact Proj.map_toSpecCoeff _ _ _ fun _ ↦ Subtype.ext rfl

private lemma projQuotientInclusion_comp {K : Type u} [CommRing K] {n : ℕ}
    {H₁ H₂ H₃ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)}
    (h12 : H₁ ≤ H₂) (h23 : H₂ ≤ H₃) :
    projQuotientInclusion h23 ≫ projQuotientInclusion h12 =
      projQuotientInclusion (h12.trans h23) := by
  rw [projQuotientInclusion, projQuotientInclusion, projQuotientInclusion, ← Proj.map_comp]
  refine Proj.map_congr (DFunLike.ext _ _ fun y ↦ ?_) _ _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  rfl

/-- Closed immersion `Proj H.quotientGrading ⟶ projectiveSpace K n` via `projQuotientInclusion`. -/
private def projQuotientMap {K : Type u} [CommRing K] {n : ℕ}
    (H : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) :
    Proj H.quotientGrading ⟶ projectiveSpace K n :=
  projQuotientInclusion (bot_le : (⊥ : HomogeneousIdeal _) ≤ H)

private lemma projQuotientMap_over {K : Type u} [CommRing K] {n : ℕ}
    (H : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) :
    projQuotientMap H ≫ (projectiveSpace K n ↘ Spec (.of K)) =
      (Proj H.quotientGrading ↘ Spec (.of K)) :=
  projQuotientInclusion_over (bot_le : (⊥ : HomogeneousIdeal _) ≤ H)

/-- The `i`-th homogeneous coordinate in `k[X₀, …, Xₙ] ⧸ ⊥`. -/
private abbrev projCoord (k : Type u) [Field k] (n : ℕ) (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) k ⧸
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).toIdeal :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

/-- The `k`-algebra isomorphism identifying the homogeneous localization away from `Xᵢ` on `ℙⁿ_k`
with `MvPolynomial (Fin n) k` via dehomogenization. -/
private def projAwayEquiv (k : Type u) [Field k] (n : ℕ) (i : Fin (n + 1)) :
    HomogeneousLocalization.Away
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).quotientGrading
      (projCoord k n i) ≃ₐ[k] MvPolynomial (Fin n) k :=
  ((⊥ : HomogeneousIdeal _).awayEquivDehomogenize i).trans
    ((Ideal.quotientEquivAlgOfEq k
      (show (⊥ : HomogeneousIdeal _).toIdeal.map (TauCeti.dehomogenize i) = ⊥ from
        Ideal.map_bot)).trans
      (AlgEquiv.quotientBot k (MvPolynomial (Fin n) k)))

private lemma projAwayEquiv_mk (k : Type u) [Field k] (n : ℕ) (i : Fin (n + 1))
    {m : ℕ} {p : MvPolynomial (Fin (n + 1)) k}
    (hp : Ideal.Quotient.mk _ p ∈
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).quotientGrading
        (m • 1)) :
    projAwayEquiv k n i
        (HomogeneousLocalization.Away.mk _
          ((⊥ : HomogeneousIdeal _).mk_X_mem_quotientGrading i) m _ hp) =
      TauCeti.dehomogenize i p := by
  simp only [projAwayEquiv, AlgEquiv.trans_apply, HomogeneousIdeal.awayEquivDehomogenize_mk]
  exact AlgEquiv.quotientBot_mk (TauCeti.dehomogenize i p)

/-- The ideal on the `i`-th homogeneous localization chart `D₊(Xᵢ)` of `ℙⁿ_k` pulled back from
an ideal sheaf `𝒥` on `ℙⁿ_k`. -/
private def chartIdealAway (k : Type u) [Field k] (n : ℕ)
    (𝒥 : (projectiveSpace k n).IdealSheafData) (i : Fin (n + 1)) :
    Ideal (HomogeneousLocalization.Away
      (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).quotientGrading
      (projCoord k n i)) :=
  ((𝒥.comap (Proj.awayι _ (projCoord k n i)
    ((⊥ : HomogeneousIdeal _).mk_X_mem_quotientGrading i) Nat.one_pos)).ideal
      ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso _).hom.hom

/-- The ideal in `k[Y₀, …, Yₙ₋₁]` corresponding to `𝒥` on the `i`-th affine chart `D₊(Xᵢ)`. -/
private def chartIdeal (k : Type u) [Field k] (n : ℕ)
    (𝒥 : (projectiveSpace k n).IdealSheafData) (i : Fin (n + 1)) :
    Ideal (MvPolynomial (Fin n) k) :=
  (chartIdealAway k n 𝒥 i).map (projAwayEquiv k n i).toRingHom

/-- The canonical saturated homogeneous ideal in `k[X₀, …, Xₙ]` associated to an ideal sheaf `𝒥`
on `projectiveSpace k n`, obtained by intersecting the homogenizations of the affine chart ideals
`Jᵢ ⊆ k[Y₀, …, Yₙ₋₁]`. -/
private def canonicalHomogeneousIdeal (k : Type u) [Field k] (n : ℕ)
    (𝒥 : (projectiveSpace k n).IdealSheafData) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
  ⨅ i : Fin (n + 1), (chartIdeal k n 𝒥 i).homogenization i

private lemma canonicalHomogeneousIdeal_mono (k : Type u) [Field k] (n : ℕ)
    {𝒥₁ 𝒥₂ : (projectiveSpace k n).IdealSheafData} (h : 𝒥₁ ≤ 𝒥₂) :
    canonicalHomogeneousIdeal k n 𝒥₁ ≤ canonicalHomogeneousIdeal k n 𝒥₂ := by
  refine le_iInf fun i ↦ (iInf_le _ i).trans ?_
  rw [Ideal.le_homogenization_iff, Ideal.map_dehomogenize_homogenization]
  exact Ideal.map_mono (Ideal.map_mono ((Scheme.IdealSheafData.comap_mono _ h) _))

/-- On an affine scheme `Spec R`, every ideal sheaf `K` is recovered by `ofIdealTop` from its
global-sections ideal transported across `Scheme.ΓSpecIso R`. -/
private lemma ofIdealTop_map_ΓSpecIso_inv_eq {R : CommRingCat.{u}}
    (K : (Spec R).IdealSheafData) :
    Scheme.IdealSheafData.ofIdealTop
      (((K.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso R).hom.hom).map
        (Scheme.ΓSpecIso R).inv.hom) = K := by
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  have hres : (Spec R).presheaf.map (homOfLE (le_refl (⊤ : (Spec R).Opens))).op = 𝟙 _ :=
    (Spec R).presheaf.map_id (op ⊤)
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal, hres, CommRingCat.hom_id, Ideal.map_id,
    Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id]

/-- Pulling back an ideal sheaf along `Spec.map ψ` corresponds on global sections to pushing
forward the corresponding ideal along `ψ`. -/
private lemma comap_SpecMap_ideal_map_ΓSpecIso {R S : CommRingCat.{u}} (ψ : R ⟶ S)
    (K : (Spec R).IdealSheafData) :
    ((K.comap (Spec.map ψ)).ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso S).hom.hom =
      ((K.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso R).hom.hom).map ψ.hom := by
  have hres : (Spec S).presheaf.map (homOfLE (le_refl (⊤ : (Spec S).Opens))).op = 𝟙 _ :=
    (Spec S).presheaf.map_id (op ⊤)
  conv_lhs =>
    rw [← ofIdealTop_map_ΓSpecIso_inv_eq K, Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal, hres, CommRingCat.hom_id, Ideal.map_map,
    RingHom.id_comp, ← CommRingCat.hom_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- If `algebraMap R S x` lies in the extension of an ideal `I ⊆ R` to the localization
`S = R[1/t]`, then `t ^ N * x ∈ I` for some `N : ℕ`. -/
private lemma exists_pow_mul_mem_of_mem_map_away {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (t : R) [IsLocalization.Away t S] (I : Ideal R) {x : R}
    (hx : algebraMap R S x ∈ I.map (algebraMap R S)) :
    ∃ N : ℕ, t ^ N * x ∈ I := by
  obtain ⟨⟨⟨a, ha⟩, ⟨_, N, rfl⟩⟩, hN⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers t) S).mp hx
  have heq : algebraMap R S (t ^ N * x) = algebraMap R S a := by
    simpa only [map_mul, mul_comm (algebraMap R S (t ^ N))] using hN
  obtain ⟨⟨_, M, rfl⟩, hM⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers t) S).mp heq
  refine ⟨M + N, ?_⟩
  rw [pow_add, mul_assoc, hM]
  exact Ideal.mul_mem_left I (t ^ M) ha

/-- Chart transition lemma: if a homogeneous polynomial `q` dehomogenizes into `chartIdeal` on the
`i`-th chart, then `Xᵢ ^ N * q` dehomogenizes into `chartIdeal` on the `j`-th chart for some `N`. -/
private lemma exists_pow_X_mul_mem_chartIdeal (k : Type u) [Field k] (n : ℕ)
    (𝒥 : (projectiveSpace k n).IdealSheafData) (i j : Fin (n + 1)) {d : ℕ}
    {q : MvPolynomial (Fin (n + 1)) k} (hq : q.IsHomogeneous d)
    (hqi_dehom : TauCeti.dehomogenize i q ∈ chartIdeal k n 𝒥 i) :
    ∃ N : ℕ, TauCeti.dehomogenize j (MvPolynomial.X i ^ N * q) ∈ chartIdeal k n 𝒥 j := by
  let B : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := ⊥
  let 𝒥' : (Proj B.quotientGrading).IdealSheafData := 𝒥
  have hx : ∀ l, projCoord k n l ∈ B.quotientGrading 1 := fun l ↦ B.mk_X_mem_quotientGrading l
  have hq_mem : Ideal.Quotient.mk B.toIdeal q ∈ B.quotientGrading (d • 1) := by
    simpa only [smul_eq_mul, mul_one] using TauCeti.GradedAlgebra.mk_mem_quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) B.toIdeal
      (show q ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d from hq)
  let q_mk : ∀ l, HomogeneousLocalization.Away B.quotientGrading (projCoord k n l) := fun l ↦
    HomogeneousLocalization.Away.mk B.quotientGrading (hx l) d _ hq_mem
  have hqi : q_mk i ∈ chartIdealAway k n 𝒥 i := by
    have hmem : projAwayEquiv k n i (q_mk i) ∈ chartIdeal k n 𝒥 i := by
      rwa [projAwayEquiv_mk k n i hq_mem]
    obtain ⟨z, hz, hze⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (projAwayEquiv k n i).surjective).mp hmem
    rwa [(projAwayEquiv k n i).injective hze] at hz
  let φ_i := HomogeneousLocalization.awayMap (𝒜 := B.quotientGrading) (f := projCoord k n i)
    (g := projCoord k n j) (x := projCoord k n i * projCoord k n j) (hx j) rfl
  let φ_j := HomogeneousLocalization.awayMap (𝒜 := B.quotientGrading) (f := projCoord k n j)
    (g := projCoord k n i) (x := projCoord k n i * projCoord k n j) (hx i)
    (mul_comm (projCoord k n i) (projCoord k n j))
  have hsq : Spec.map (CommRingCat.ofHom φ_i) ≫
        Proj.awayι B.quotientGrading (projCoord k n i) (hx i) Nat.one_pos =
      Spec.map (CommRingCat.ofHom φ_j) ≫
        Proj.awayι B.quotientGrading (projCoord k n j) (hx j) Nat.one_pos := by
    rw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
  have hmap_eq : (chartIdealAway k n 𝒥 i).map φ_i = (chartIdealAway k n 𝒥 j).map φ_j := by
    have haway_def : ∀ l, chartIdealAway k n 𝒥 l =
        ((𝒥'.comap (Proj.awayι B.quotientGrading (projCoord k n l) (hx l) Nat.one_pos)).ideal
          ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso _).hom.hom := fun _ ↦ rfl
    have hc : (𝒥'.comap (Proj.awayι B.quotientGrading (projCoord k n i) (hx i) Nat.one_pos)).comap
          (Spec.map (CommRingCat.ofHom φ_i)) =
        (𝒥'.comap (Proj.awayι B.quotientGrading (projCoord k n j) (hx j) Nat.one_pos)).comap
          (Spec.map (CommRingCat.ofHom φ_j)) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hsq]
    have h1 := comap_SpecMap_ideal_map_ΓSpecIso (CommRingCat.ofHom φ_i)
      (𝒥'.comap (Proj.awayι B.quotientGrading (projCoord k n i) (hx i) Nat.one_pos))
    have h2 := comap_SpecMap_ideal_map_ΓSpecIso (CommRingCat.ofHom φ_j)
      (𝒥'.comap (Proj.awayι B.quotientGrading (projCoord k n j) (hx j) Nat.one_pos))
    rw [haway_def i, haway_def j]
    exact h1.symm.trans ((congrArg (fun K : (Spec _).IdealSheafData ↦
      (K.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso _).hom.hom) hc).trans h2)
  let t_j := HomogeneousLocalization.Away.isLocalizationElem (hx j) (hx i)
  have hrel : φ_j (q_mk j) = φ_j t_j ^ d * φ_i (q_mk i) := by
    ext
    simp only [φ_i, φ_j, q_mk, t_j, HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_pow, Localization.mk_mul, pow_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by
      simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
      ring⟩
  have hmem_j : φ_j (q_mk j) ∈ (chartIdealAway k n 𝒥 j).map φ_j := by
    rw [← hmap_eq, hrel]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ_i hqi)
  let _ := φ_j.toAlgebra
  have _ : IsLocalization.Away t_j
      (HomogeneousLocalization.Away B.quotientGrading (projCoord k n i * projCoord k n j)) :=
    HomogeneousLocalization.Away.isLocalization_mul (hx j) (hx i)
      (mul_comm (projCoord k n i) (projCoord k n j)) Nat.one_ne_zero
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_mem_map_away t_j (chartIdealAway k n 𝒥 j) hmem_j
  refine ⟨N, ?_⟩
  have hmem_e : projAwayEquiv k n j (t_j ^ N * q_mk j) ∈ chartIdeal k n 𝒥 j :=
    Ideal.mem_map_of_mem (projAwayEquiv k n j).toRingHom hN
  have he_t : projAwayEquiv k n j t_j = TauCeti.dehomogenize j (MvPolynomial.X i) := by
    have ht_eq : t_j = HomogeneousLocalization.Away.mk B.quotientGrading (hx j) 1
        (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i)) (by simpa only [one_smul] using hx i) := by
      ext
      simp only [t_j, HomogeneousLocalization.Away.isLocalizationElem,
        HomogeneousLocalization.Away.val_mk, pow_one]
      rfl
    rw [ht_eq]
    exact projAwayEquiv_mk k n j (by simpa only [one_smul] using hx i)
  have he_q : projAwayEquiv k n j (q_mk j) = TauCeti.dehomogenize j q :=
    projAwayEquiv_mk k n j hq_mem
  simpa only [map_mul, map_pow, he_t, he_q] using hmem_e

private lemma map_dehomogenize_canonicalHomogeneousIdeal (k : Type u) [Field k] (n : ℕ)
    (𝒥 : (projectiveSpace k n).IdealSheafData) (i : Fin (n + 1)) :
    (canonicalHomogeneousIdeal k n 𝒥).toIdeal.map (TauCeti.dehomogenize i) =
      chartIdeal k n 𝒥 i := by
  refine le_antisymm (Ideal.le_homogenization_iff.mp (iInf_le _ i)) fun p hp ↦ ?_
  let d := p.totalDegree
  obtain ⟨q, hq, rfl⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i (le_refl d)
  have hNj : ∀ j : Fin (n + 1), ∃ N : ℕ,
      TauCeti.dehomogenize j (MvPolynomial.X i ^ N * q) ∈ chartIdeal k n 𝒥 j :=
    fun j ↦ exists_pow_X_mul_mem_chartIdeal k n 𝒥 i j hq hp
  choose N hN using hNj
  let M : ℕ := Finset.univ.sup N
  have hM_mem : MvPolynomial.X i ^ M * q ∈ (canonicalHomogeneousIdeal k n 𝒥).toIdeal := by
    simp only [canonicalHomogeneousIdeal, HomogeneousIdeal.toIdeal_iInf, Ideal.mem_iInf]
    intro j
    refine (Ideal.mem_homogenization_iff_of_isHomogeneous
      (((MvPolynomial.isHomogeneous_X k i).pow M).mul hq)).mpr ?_
    have hfac : MvPolynomial.X i ^ M * q =
        MvPolynomial.X i ^ (M - N j) * (MvPolynomial.X i ^ N j * q) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ j))]
    rw [hfac, map_mul]
    exact Ideal.mul_mem_left _ _ (hN j)
  have hmem := Ideal.mem_map_of_mem (TauCeti.dehomogenize i) hM_mem
  simpa only [map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow,
    one_mul] using hmem

/-- Restricting the closed immersion `projQuotientInclusion (bot_le : ⊥ ≤ H)` to the standard
affine chart `D₊(Xᵢ)` yields a Cartesian square whose top arrow is `Spec.map` of the localized
quotient map. -/
private lemma isPullback_awayι_projQuotientInclusion (k : Type u) [Field k] (n : ℕ)
    (H : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) (i : Fin (n + 1)) :
    let B : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := ⊥
    let fH := quotientFactorGradedHom (bot_le : B ≤ H)
    let ψ : HomogeneousLocalization.Away B.quotientGrading (projCoord k n i) →+*
        HomogeneousLocalization.Away H.quotientGrading (fH (projCoord k n i)) :=
      HomogeneousLocalization.Away.map fH (projCoord k n i)
    IsPullback (Spec.map (CommRingCat.ofHom ψ))
      (Proj.awayι H.quotientGrading (fH (projCoord k n i))
        (fH.map_mem (B.mk_X_mem_quotientGrading i)) Nat.one_pos)
      (Proj.awayι B.quotientGrading (projCoord k n i) (B.mk_X_mem_quotientGrading i) Nat.one_pos)
      (projQuotientInclusion (bot_le : B ≤ H)) := by
  let B : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := ⊥
  let fH := quotientFactorGradedHom (bot_le : B ≤ H)
  let ι_H : Proj H.quotientGrading ⟶ Proj B.quotientGrading :=
    projQuotientInclusion (bot_le : B ≤ H)
  let ψ : HomogeneousLocalization.Away B.quotientGrading (projCoord k n i) →+*
      HomogeneousLocalization.Away H.quotientGrading (fH (projCoord k n i)) :=
    HomogeneousLocalization.Away.map fH (projCoord k n i)
  let iso_i := Proj.basicOpenIsoSpec B.quotientGrading (projCoord k n i)
    (B.mk_X_mem_quotientGrading i) Nat.one_pos
  let iso_H := Proj.basicOpenIsoSpec H.quotientGrading (fH (projCoord k n i))
    (fH.map_mem (B.mk_X_mem_quotientGrading i)) Nat.one_pos
  have hfH_surj : Function.Surjective fH := fun y ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk B.toIdeal p, rfl⟩
  have hpre : ι_H ⁻¹ᵁ Proj.basicOpen B.quotientGrading (projCoord k n i) =
      Proj.basicOpen H.quotientGrading (fH (projCoord k n i)) :=
    Proj.map_preimage_basicOpen fH _ (projCoord k n i)
  have haway_comm : Proj.awayι H.quotientGrading (fH (projCoord k n i))
        (fH.map_mem (B.mk_X_mem_quotientGrading i)) Nat.one_pos ≫ ι_H =
      Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι B.quotientGrading (projCoord k n i) (B.mk_X_mem_quotientGrading i) Nat.one_pos :=
    Proj.awayι_comp_map fH
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _ hfH_surj) Nat.one_pos
      (projCoord k n i) (B.mk_X_mem_quotientGrading i)
  refine (isPullback_morphismRestrict ι_H
      (Proj.basicOpen B.quotientGrading (projCoord k n i))).of_iso
    (Scheme.isoOfEq _ hpre ≪≫ iso_H) iso_i (Iso.refl _) (Iso.refl _) ?_ ?_
    (by rw [Iso.refl_hom, Category.comp_id]; exact (Iso.hom_inv_id_assoc iso_i _).symm)
    (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
  · rw [← cancel_mono (Proj.awayι B.quotientGrading (projCoord k n i)
      (B.mk_X_mem_quotientGrading i) Nat.one_pos)]
    simp only [Category.assoc]
    change (ι_H ∣_ Proj.basicOpen B.quotientGrading (projCoord k n i)) ≫
        (iso_i.hom ≫ iso_i.inv ≫ (Proj.basicOpen B.quotientGrading (projCoord k n i)).ι) =
      (Scheme.isoOfEq _ hpre).hom ≫ iso_H.hom ≫ Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι B.quotientGrading (projCoord k n i) (B.mk_X_mem_quotientGrading i) Nat.one_pos
    rw [Iso.hom_inv_id_assoc, morphismRestrict_ι, ← haway_comm]
    change (ι_H ⁻¹ᵁ Proj.basicOpen B.quotientGrading (projCoord k n i)).ι ≫ ι_H =
      (Scheme.isoOfEq _ hpre).hom ≫ (iso_H.hom ≫ iso_H.inv ≫
        (Proj.basicOpen H.quotientGrading (fH (projCoord k n i))).ι) ≫ ι_H
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, Scheme.isoOfEq_hom_ι]
  · simp only [Iso.refl_hom, Category.comp_id]
    change (ι_H ⁻¹ᵁ Proj.basicOpen B.quotientGrading (projCoord k n i)).ι =
      (Scheme.isoOfEq _ hpre).hom ≫ iso_H.hom ≫ iso_H.inv ≫
        (Proj.basicOpen H.quotientGrading (fH (projCoord k n i))).ι
    rw [Iso.hom_inv_id_assoc, Scheme.isoOfEq_hom_ι]

/-- On the `i`-th chart `D₊(Xᵢ)`, the kernel of the homogeneous localization quotient map
associated to `canonicalHomogeneousIdeal k n 𝒥` equals `chartIdealAway k n 𝒥 i`. -/
private lemma ker_awayMap_canonicalHomogeneousIdeal (k : Type u) [Field k] (n : ℕ)
    (𝒥 : (projectiveSpace k n).IdealSheafData) (i : Fin (n + 1)) :
    let B : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := ⊥
    let H := canonicalHomogeneousIdeal k n 𝒥
    RingHom.ker (HomogeneousLocalization.Away.map (quotientFactorGradedHom (bot_le : B ≤ H))
      (projCoord k n i)) = chartIdealAway k n 𝒥 i := by
  let B : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := ⊥
  let H := canonicalHomogeneousIdeal k n 𝒥
  let ψ : HomogeneousLocalization.Away B.quotientGrading (projCoord k n i) →+*
      HomogeneousLocalization.Away H.quotientGrading
        (Ideal.Quotient.mk H.toIdeal (MvPolynomial.X i)) :=
    HomogeneousLocalization.Away.map (quotientFactorGradedHom (bot_le : B ≤ H)) (projCoord k n i)
  have hcomm : ∀ z, H.awayEquivDehomogenize i (ψ z) =
      Ideal.Quotient.mk (H.toIdeal.map (TauCeti.dehomogenize i)) (projAwayEquiv k n i z) := by
    intro z
    obtain ⟨m, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective B.quotientGrading
      (B.mk_X_mem_quotientGrading i) z
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
    have hpH : Ideal.Quotient.mk H.toIdeal p ∈ H.quotientGrading (m • 1) :=
      TauCeti.GradedAlgebra.mk_mem_quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) H.toIdeal hp
    have hψ : ψ (HomogeneousLocalization.Away.mk B.quotientGrading (B.mk_X_mem_quotientGrading i) m
          (Ideal.Quotient.mk B.toIdeal p) ha) =
        HomogeneousLocalization.Away.mk H.quotientGrading (H.mk_X_mem_quotientGrading i) m
          (Ideal.Quotient.mk H.toIdeal p) hpH := rfl
    rw [hψ, H.awayEquivDehomogenize_mk i hpH, projAwayEquiv_mk k n i ha]
  ext z
  change ψ z = 0 ↔ z ∈ chartIdealAway k n 𝒥 i
  rw [← map_eq_zero_iff (H.awayEquivDehomogenize i) (H.awayEquivDehomogenize i).injective, hcomm z,
    Ideal.Quotient.eq_zero_iff_mem, map_dehomogenize_canonicalHomogeneousIdeal k n 𝒥 i,
    chartIdeal, Ideal.mem_map_iff_of_surjective (projAwayEquiv k n i).toRingHom
      (projAwayEquiv k n i).surjective]
  exact ⟨fun ⟨w, hw, hwe⟩ ↦ (projAwayEquiv k n i).injective hwe ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩

private lemma ker_projQuotientInclusion_comap_awayι (k : Type u) [Field k] (n : ℕ)
    (𝒥' : (Proj (⊥ : HomogeneousIdeal
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).quotientGrading).IdealSheafData)
    (i : Fin (n + 1)) :
    (projQuotientInclusion
        (bot_le : (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) ≤
          canonicalHomogeneousIdeal k n 𝒥')).ker.comap
        (Proj.awayι _ (projCoord k n i)
          ((⊥ : HomogeneousIdeal _).mk_X_mem_quotientGrading i) Nat.one_pos) =
      𝒥'.comap (Proj.awayι _ (projCoord k n i)
        ((⊥ : HomogeneousIdeal _).mk_X_mem_quotientGrading i) Nat.one_pos) := by
  let B : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := ⊥
  let H := canonicalHomogeneousIdeal k n 𝒥'
  let ι_H : Proj H.quotientGrading ⟶ Proj B.quotientGrading :=
    projQuotientInclusion (bot_le : B ≤ H)
  have _ : IsClosedImmersion ι_H := isClosedImmersion_projQuotientInclusion bot_le
  have _ : QuasiCompact ι_H := inferInstance
  let fH := quotientFactorGradedHom (bot_le : B ≤ H)
  let ψ : HomogeneousLocalization.Away B.quotientGrading (projCoord k n i) →+*
      HomogeneousLocalization.Away H.quotientGrading (fH (projCoord k n i)) :=
    HomogeneousLocalization.Away.map fH (projCoord k n i)
  rw [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback_of_isOpenImmersion
      (Proj.awayι B.quotientGrading (projCoord k n i) (B.mk_X_mem_quotientGrading i) Nat.one_pos)
      (isPullback_awayι_projQuotientInclusion k n H i),
    Scheme.Hom.ker_Spec_map]
  have hker_ψ : RingHom.ker (CommRingCat.ofHom ψ).hom =
      ((𝒥'.comap (Proj.awayι B.quotientGrading (projCoord k n i) (B.mk_X_mem_quotientGrading i)
        Nat.one_pos)).ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso _).hom.hom :=
    ker_awayMap_canonicalHomogeneousIdeal k n 𝒥' i
  rw [hker_ψ]
  exact ofIdealTop_map_ΓSpecIso_inv_eq _

private lemma ker_projQuotientMap_canonicalHomogeneousIdeal (k : Type u) [Field k] (n : ℕ)
    (𝒥 : (projectiveSpace k n).IdealSheafData) :
    (projQuotientMap (canonicalHomogeneousIdeal k n 𝒥)).ker = 𝒥 := by
  let B : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := ⊥
  let H := canonicalHomogeneousIdeal k n 𝒥
  let cov : (Proj B.quotientGrading).OpenCover :=
    (Proj B.quotientGrading).openCoverOfIsOpenCover
      (fun i : Fin (n + 1) ↦ Proj.basicOpen B.quotientGrading (projCoord k n i))
      B.iSup_basicOpen_eq_top
  change (projQuotientInclusion (bot_le : B ≤ H)).ker =
    (𝒥 : (Proj B.quotientGrading).IdealSheafData)
  refine Scheme.IdealSheafData.ext_of_comap_openCover cov fun i_cov ↦ ?_
  let i : Fin (n + 1) := i_cov
  let ι_H : Proj H.quotientGrading ⟶ Proj B.quotientGrading :=
    projQuotientInclusion (bot_le : B ≤ H)
  let 𝒥' : (Proj B.quotientGrading).IdealSheafData := 𝒥
  change ι_H.ker.comap (Proj.basicOpen B.quotientGrading (projCoord k n i)).ι =
    𝒥'.comap (Proj.basicOpen B.quotientGrading (projCoord k n i)).ι
  let iso_i := Proj.basicOpenIsoSpec B.quotientGrading (projCoord k n i)
    (B.mk_X_mem_quotientGrading i) Nat.one_pos
  have hcomp_eq : iso_i.inv ≫ (Proj.basicOpen B.quotientGrading (projCoord k n i)).ι =
      Proj.awayι B.quotientGrading (projCoord k n i) (B.mk_X_mem_quotientGrading i) Nat.one_pos :=
    rfl
  have haway := ker_projQuotientInclusion_comap_awayι k n 𝒥' i
  rw [← hcomp_eq, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp] at haway
  have h1 := congrArg (Scheme.IdealSheafData.comap · iso_i.hom) haway
  simp only [← Scheme.IdealSheafData.comap_comp, ← Category.assoc] at h1
  rw [iso_i.hom_inv_id, Category.id_comp] at h1
  exact h1

/-- Lift a multivariate polynomial over `k` to a subfield `K₀` (zeroing any coefficients outside
`K₀`). -/
private def liftMvPoly {k : Type u} [Field k] {n : ℕ} (K₀ : Subfield k)
    (p : MvPolynomial (Fin (n + 1)) k) : MvPolynomial (Fin (n + 1)) K₀ := by
  classical
  exact ∑ m ∈ p.support, if h : p.coeff m ∈ K₀ then MvPolynomial.monomial m ⟨p.coeff m, h⟩ else 0

private lemma map_liftMvPoly {k : Type u} [Field k] {n : ℕ} (K₀ : Subfield k)
    {p : MvPolynomial (Fin (n + 1)) k} (hp : ∀ m ∈ p.support, p.coeff m ∈ K₀) :
    MvPolynomial.map K₀.subtype (liftMvPoly K₀ p) = p := by
  classical
  rw [liftMvPoly, map_sum]
  calc ∑ m ∈ p.support, MvPolynomial.map K₀.subtype
        (if h : p.coeff m ∈ K₀ then MvPolynomial.monomial m ⟨p.coeff m, h⟩ else 0)
      = ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        simp only [hp m hm, ↓reduceDIte, MvPolynomial.map_monomial]; rfl
    _ = p := p.as_sum.symm

private lemma isHomogeneous_liftMvPoly {k : Type u} [Field k] {n : ℕ} (K₀ : Subfield k)
    {p : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (hp : p.IsHomogeneous d) :
    (liftMvPoly K₀ p).IsHomogeneous d := by
  classical
  rw [liftMvPoly]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  split_ifs with h
  · exact MvPolynomial.isHomogeneous_monomial (d := m) (⟨p.coeff m, h⟩ : K₀)
      (by rw [Finsupp.degree_eq_weight_one]; exact hp (MvPolynomial.mem_support_iff.mp hm))
  · exact MvPolynomial.isHomogeneous_zero _ _ _

/-- Every homogeneous ideal `H` of `k[X₀, …, Xₙ]` is generated by a finite set of homogeneous
polynomials. -/
private lemma exists_finset_homogeneous_span {k : Type u} [Field k] {n : ℕ}
    (H : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) :
    ∃ G : Finset (MvPolynomial (Fin (n + 1)) k),
      (∀ g ∈ G, ∃ d, g.IsHomogeneous d) ∧ Ideal.span (G : Set _) = H.toIdeal := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian H.toIdeal
  let G := s.biUnion fun p ↦ (Finset.range (p.totalDegree + 1)).image (p.homogeneousComponent ·)
  refine ⟨G, ?_, le_antisymm ?_ ?_⟩
  · intro g hg
    obtain ⟨p, -, d, -, rfl⟩ := by simpa [G] using hg
    exact ⟨d, MvPolynomial.homogeneousComponent_isHomogeneous d p⟩
  · rw [Ideal.span_le]
    intro g hg
    obtain ⟨p, hp, d, -, rfl⟩ := by simpa [G] using hg
    have hpm : p ∈ H.toIdeal := by rw [← hs]; exact Ideal.subset_span hp
    exact (MvPolynomial.mem_iff_homogeneousComponent_mem H.isHomogeneous p).mp hpm d
  · rw [← hs, Ideal.span_le]
    intro p hp
    rw [← MvPolynomial.sum_homogeneousComponent p]
    refine Ideal.sum_mem _ fun d hd ↦ Ideal.subset_span ?_
    simp only [G, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image]
    exact ⟨p, hp, d,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_range_succ_iff.mp hd)), rfl⟩

/-- Lift a finite set of homogeneous polynomials over `k` to a homogeneous ideal over a subfield
`K₀`. -/
private def liftHomIdeal {k : Type u} [Field k] {n : ℕ} (K₀ : Subfield k)
    (G : Finset (MvPolynomial (Fin (n + 1)) k)) (hG : ∀ g ∈ G, ∃ d, g.IsHomogeneous d) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K₀) :=
  ⟨Ideal.span (liftMvPoly K₀ '' (G : Set _)),
    Ideal.homogeneous_span _ _ fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨d, hd⟩ := hG q hq
      exact ⟨d, isHomogeneous_liftMvPoly K₀ hd⟩⟩

private lemma map_liftHomIdeal {k : Type u} [Field k] {n : ℕ} (K₀ : Subfield k)
    (G : Finset (MvPolynomial (Fin (n + 1)) k)) (hG : ∀ g ∈ G, ∃ d, g.IsHomogeneous d)
    (hcoeff : ∀ p ∈ G, ∀ m ∈ p.support, p.coeff m ∈ K₀) :
    (liftHomIdeal K₀ G hG).toIdeal.map (MvPolynomial.map (algebraMap K₀ k)) =
      Ideal.span (G : Set _) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨q, hq, rfl⟩
    change MvPolynomial.map K₀.subtype (liftMvPoly K₀ q) ∈ Ideal.span (G : Set _)
    rw [map_liftMvPoly K₀ (hcoeff q hq)]
    exact Ideal.subset_span hq
  · refine Ideal.span_le.mpr fun p hp ↦ ?_
    rw [← map_liftMvPoly K₀ (hcoeff p hp)]
    exact Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap K₀ k))
      (Ideal.subset_span ⟨p, hp, rfl⟩)

/-- Pushforward of a homogeneous ideal along a ring homomorphism `φ : K₁ →+* K₂`. -/
private def mapHomogeneousIdeal {K₁ K₂ : Type u} [Field K₁] [CommRing K₂] {n : ℕ} (φ : K₁ →+* K₂)
    (H₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K₁)) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K₂) :=
  ⟨H₀.toIdeal.map (MvPolynomial.map φ), by
    obtain ⟨G₀, hG₀_hom, hG₀_span⟩ := exists_finset_homogeneous_span H₀
    rw [← hG₀_span, Ideal.map_span]
    refine Ideal.homogeneous_span _ _ fun p hp ↦ ?_
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨d₀, hd₀⟩ := hG₀_hom q hq
    exact ⟨d₀, hd₀.map φ⟩⟩

/-- Every projective scheme over a field `k` admits a closed immersion into `projectiveSpace k n`
over `Spec k` for some `n : ℕ`. -/
private lemma exists_closedImmersion_projectiveSpace (k : Type u) [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [X.IsProjectiveOver k] :
    ∃ (n : ℕ) (ι : X ⟶ projectiveSpace k n),
      IsClosedImmersion ι ∧ ι.IsOver (Spec (.of k)) := by
  obtain ⟨M, _, _, _, i, _, _⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := k) (X := X)
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  by_cases hM : Module.finrank k M = 0
  · have hsub : Subsingleton M := by
      have h0 : ∀ m : M, m = 0 := fun m ↦ by
        by_contra hm
        have hpos : 0 < Module.finrank k M :=
          Module.finrank_pos_iff_exists_ne_zero.mpr ⟨m, hm⟩
        omega
      exact ⟨fun a b ↦ by rw [h0 a, h0 b]⟩
    have hEmpProj : IsEmpty (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M)) := by
      refine ⟨fun (y : ProjectiveSpectrum _) ↦ y.not_irrelevant_le ?_⟩
      change (HomogeneousIdeal.irrelevant _).toIdeal ≤ y.asHomogeneousIdeal.toIdeal
      rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
      rintro x hx
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hx
      obtain ⟨d, hd, hxd⟩ := hx
      have htop : (⊤ : Subalgebra k (SymmetricAlgebra k M)) ≤ ⊥ :=
        calc (⊤ : Subalgebra k (SymmetricAlgebra k M))
            = Algebra.adjoin k (Set.range (SymmetricAlgebra.ι k M)) :=
              (SymmetricAlgebra.adjoin_range_ι (R := k) (M := M)).symm
          _ ≤ ⊥ := Algebra.adjoin_le_iff.mpr fun _ ⟨m, hm⟩ ↦
              hm ▸ Subsingleton.elim m 0 ▸ (map_zero (SymmetricAlgebra.ι k M)).symm ▸ zero_mem _
      obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (htop (Algebra.mem_top (x := x)))
      subst hr
      have h0 : algebraMap k (SymmetricAlgebra k M) r ∈
          TauCeti.SymmetricAlgebra.homogeneousSubmodule k M 0 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r SetLike.GradedOne.one_mem
      have hzero : algebraMap k (SymmetricAlgebra k M) r = 0 := by
        have h1 := DirectSum.decompose_of_mem_same
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M) hxd
        have h2 := DirectSum.decompose_of_mem_ne
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M) h0 hd.ne
        exact h1.symm.trans h2
      exact hzero ▸ y.asHomogeneousIdeal.toIdeal.zero_mem
    have _ : IsEmpty X := Function.isEmpty i.base
    let Htop : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 1) k) := ⊤
    have _ : IsEmpty (Proj Htop.quotientGrading) := by
      refine ⟨fun (y : ProjectiveSpectrum _) ↦ y.not_irrelevant_le ?_⟩
      have _ : Subsingleton (MvPolynomial (Fin 1) k ⧸ Htop.toIdeal) :=
        Ideal.Quotient.subsingleton_iff.mpr rfl
      intro z _
      rw [Subsingleton.elim z 0]; exact y.asHomogeneousIdeal.toIdeal.zero_mem
    let eEmp : X ⟶ Proj Htop.quotientGrading :=
      inv (emptyIsInitial.to X) ≫ emptyIsInitial.to (Proj Htop.quotientGrading)
    have _ : IsIso eEmp := inferInstance
    have _ : IsClosedImmersion (projQuotientMap Htop) :=
      isClosedImmersion_projQuotientInclusion bot_le
    refine ⟨0, eEmp ≫ projQuotientMap Htop, inferInstance, ⟨?_⟩⟩
    exact (emptyIsInitial.ofIso (asIso (emptyIsInitial.to X))).hom_ext _ _
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hM
    let b : Module.Basis (Fin (n + 1)) k M := (Module.finBasis k M).reindex (finCongr hn)
    exact ⟨n, i ≫ (projSymmetricAlgebraIsoProjectiveSpace b).hom, inferInstance, inferInstance⟩

/-- Pullback compatibility for descending a closed subscheme `J` of `X` via a homogeneous ideal
`H_J ≥ H_X` whose generators descend to `H_J₀ ≥ H_X₀` over a subfield `K₀ ⊆ k`. -/
private lemma comap_ker_projQuotientInclusion_eq {k : Type u} [Field k] (K₀ : Subfield k)
    {X : Scheme.{u}} {n : ℕ} (ι : X ⟶ projectiveSpace k n) [IsClosedImmersion ι]
    (H_X H_J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
    (H_X₀ H_J₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K₀))
    (hle : H_X ≤ H_J) (hle₀ : H_X₀ ≤ H_J₀)
    (hX_map : H_X₀.toIdeal.map (MvPolynomial.map (algebraMap K₀ k)) = H_X.toIdeal)
    (hJ_map : H_J₀.toIdeal.map (MvPolynomial.map (algebraMap K₀ k)) = H_J.toIdeal)
    (hfX : HomogeneousIdeal.irrelevant H_X.quotientGrading ≤
      (HomogeneousIdeal.irrelevant H_X₀.quotientGrading).map
        (quotientGradedHom (algebraMap K₀ k) H_X₀ H_X hX_map.le))
    (hpbX : IsPullback (Proj.map _ hfX) (Proj H_X.quotientGrading ↘ Spec (.of k))
      (Proj H_X₀.quotientGrading ↘ Spec (.of K₀))
      (Spec.map (CommRingCat.ofHom (algebraMap K₀ k))))
    (eX : X ≅ Proj H_X.quotientGrading) (heX_fac : eX.hom ≫ projQuotientMap H_X = ι)
    (J : X.IdealSheafData) (hker : (projQuotientMap H_J).ker = J.map ι) :
    (projQuotientInclusion hle₀).ker.comap (eX.hom ≫ Proj.map _ hfX) = J := by
  obtain ⟨hfJ, hpbJ⟩ := isPullback_projQuotient_of_map H_J₀ H_J hJ_map
  have _ : IsClosedImmersion (projQuotientInclusion hle₀) :=
    isClosedImmersion_projQuotientInclusion hle₀
  have _ : IsClosedImmersion (projQuotientMap H_X) :=
    isClosedImmersion_projQuotientInclusion bot_le
  have hcomm_j : projQuotientInclusion hle ≫ Proj.map _ hfX =
      Proj.map _ hfJ ≫ projQuotientInclusion hle₀ := by
    rw [projQuotientInclusion, projQuotientInclusion, ← Proj.map_comp, ← Proj.map_comp]
    refine Proj.map_congr (DFunLike.ext _ _ fun y ↦ ?_) _ _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl
  have hpb_top : IsPullback (Proj.map _ hfJ) (projQuotientInclusion hle)
      (projQuotientInclusion hle₀) (Proj.map _ hfX) :=
    IsPullback.of_bot
      (by simpa only [projQuotientInclusion_over hle, projQuotientInclusion_over hle₀] using hpbJ)
      hcomm_j.symm hpbX
  have hker_comap := Scheme.IdealSheafData.ker_eq_comap_of_isPullback
    (projQuotientInclusion hle₀) hpb_top.flip
  have hcomp_proj : projQuotientInclusion hle ≫ projQuotientMap H_X = projQuotientMap H_J :=
    projQuotientInclusion_comp bot_le hle
  rw [Scheme.IdealSheafData.comap_comp, ← hker_comap,
    ← Scheme.Hom.comap_ker_comp_of_isClosedImmersion (projQuotientInclusion hle)
      (projQuotientMap H_X),
    hcomp_proj, ← Scheme.IdealSheafData.comap_comp, heX_fac, hker,
    Scheme.IdealSheafData.comap_map_of_isClosedImmersion]

/-- Descend a closed subscheme `ι : X ⟶ projectiveSpace k n` over `Spec k` together with three
ideal sheaves `I, I₁, I₂` on `X` to a countable subfield `K₀ ⊆ k`. -/
private lemma exists_countable_descent_three_ideals (k : Type u) [Field k]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] {n : ℕ}
    (ι : X ⟶ projectiveSpace k n) [IsClosedImmersion ι] [ι.IsOver (Spec (.of k))]
    (I I₁ I₂ : X.IdealSheafData) :
    ∃ (K₀ : Subfield k) (_ : Countable K₀)
      (H_X₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K₀))
      (g : X ⟶ Proj H_X₀.quotientGrading)
      (I₀ I₁₀ I₂₀ : (Proj H_X₀.quotientGrading).IdealSheafData),
      IsPullback g (X ↘ Spec (.of k)) (Proj H_X₀.quotientGrading ↘ Spec (.of K₀))
        (Spec.map (CommRingCat.ofHom (algebraMap K₀ k))) ∧
      I₀.comap g = I ∧ I₁₀.comap g = I₁ ∧ I₂₀.comap g = I₂ := by
  classical
  let H_X := canonicalHomogeneousIdeal k n ι.ker
  let H_I := canonicalHomogeneousIdeal k n (I.map ι)
  let H_1 := canonicalHomogeneousIdeal k n (I₁.map ι)
  let H_2 := canonicalHomogeneousIdeal k n (I₂.map ι)
  have hH_X : (projQuotientMap H_X).ker = ι.ker :=
    ker_projQuotientMap_canonicalHomogeneousIdeal k n ι.ker
  have hH_I : (projQuotientMap H_I).ker = I.map ι :=
    ker_projQuotientMap_canonicalHomogeneousIdeal k n (I.map ι)
  have hH_1 : (projQuotientMap H_1).ker = I₁.map ι :=
    ker_projQuotientMap_canonicalHomogeneousIdeal k n (I₁.map ι)
  have hH_2 : (projQuotientMap H_2).ker = I₂.map ι :=
    ker_projQuotientMap_canonicalHomogeneousIdeal k n (I₂.map ι)
  have hX_le_I : H_X ≤ H_I := canonicalHomogeneousIdeal_mono k n (Scheme.Hom.le_ker_comp _ ι)
  have hX_le_1 : H_X ≤ H_1 := canonicalHomogeneousIdeal_mono k n (Scheme.Hom.le_ker_comp _ ι)
  have hX_le_2 : H_X ≤ H_2 := canonicalHomogeneousIdeal_mono k n (Scheme.Hom.le_ker_comp _ ι)
  obtain ⟨G_X, hGX_hom, hGX_span⟩ := exists_finset_homogeneous_span H_X
  obtain ⟨G_I, hGI_hom, hGI_span⟩ := exists_finset_homogeneous_span H_I
  obtain ⟨G_1, hG1_hom, hG1_span⟩ := exists_finset_homogeneous_span H_1
  obtain ⟨G_2, hG2_hom, hG2_span⟩ := exists_finset_homogeneous_span H_2
  let G_all := G_X ∪ G_I ∪ G_1 ∪ G_2
  let S : Finset k := G_all.biUnion fun p ↦ p.support.image p.coeff
  let K₀ : Subfield k := Subfield.closure (S : Set k)
  have hK₀_cnt : Countable K₀ := countable_subfield_closure_finset S
  have hcoeff : ∀ p ∈ G_all, ∀ m ∈ p.support, p.coeff m ∈ K₀ := fun p hp m hm ↦
    Subfield.subset_closure (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hm⟩)
  let H_X₀ := liftHomIdeal K₀ G_X hGX_hom
  let H_I₀ := H_X₀ ⊔ liftHomIdeal K₀ G_I hGI_hom
  let H_1₀ := H_X₀ ⊔ liftHomIdeal K₀ G_1 hG1_hom
  let H_2₀ := H_X₀ ⊔ liftHomIdeal K₀ G_2 hG2_hom
  have hX_map : H_X₀.toIdeal.map (MvPolynomial.map (algebraMap K₀ k)) = H_X.toIdeal :=
    (map_liftHomIdeal K₀ G_X hGX_hom fun p hp ↦ hcoeff p (by simp [G_all, hp])).trans hGX_span
  have hI_map : H_I₀.toIdeal.map (MvPolynomial.map (algebraMap K₀ k)) = H_I.toIdeal := by
    rw [HomogeneousIdeal.toIdeal_sup, Ideal.map_sup, hX_map,
      map_liftHomIdeal K₀ G_I hGI_hom fun p hp ↦ hcoeff p (by simp [G_all, hp]), hGI_span]
    exact sup_eq_right.mpr hX_le_I
  have h1_map : H_1₀.toIdeal.map (MvPolynomial.map (algebraMap K₀ k)) = H_1.toIdeal := by
    rw [HomogeneousIdeal.toIdeal_sup, Ideal.map_sup, hX_map,
      map_liftHomIdeal K₀ G_1 hG1_hom fun p hp ↦ hcoeff p (by simp [G_all, hp]), hG1_span]
    exact sup_eq_right.mpr hX_le_1
  have h2_map : H_2₀.toIdeal.map (MvPolynomial.map (algebraMap K₀ k)) = H_2.toIdeal := by
    rw [HomogeneousIdeal.toIdeal_sup, Ideal.map_sup, hX_map,
      map_liftHomIdeal K₀ G_2 hG2_hom fun p hp ↦ hcoeff p (by simp [G_all, hp]), hG2_span]
    exact sup_eq_right.mpr hX_le_2
  obtain ⟨hfX, hpbX⟩ := isPullback_projQuotient_of_map H_X₀ H_X hX_map
  have _ : IsClosedImmersion (projQuotientMap H_X) :=
    isClosedImmersion_projQuotientInclusion bot_le
  let eX_hom : X ⟶ Proj H_X.quotientGrading :=
    IsClosedImmersion.lift (projQuotientMap H_X) ι hH_X.le
  have _ : IsIso eX_hom := IsClosedImmersion.isIso_lift (projQuotientMap H_X) ι hH_X
  let eX : X ≅ Proj H_X.quotientGrading := asIso eX_hom
  have heX_fac : eX.hom ≫ projQuotientMap H_X = ι :=
    IsClosedImmersion.lift_fac (projQuotientMap H_X) ι hH_X.le
  have heX_over : eX.hom ≫ (Proj H_X.quotientGrading ↘ Spec (.of k)) = (X ↘ Spec (.of k)) := by
    rw [← projQuotientMap_over H_X, ← Category.assoc, heX_fac, comp_over ι (Spec (.of k))]
  let g : X ⟶ Proj H_X₀.quotientGrading := eX.hom ≫ Proj.map _ hfX
  have hpb : IsPullback g (X ↘ Spec (.of k)) (Proj H_X₀.quotientGrading ↘ Spec (.of K₀))
      (Spec.map (CommRingCat.ofHom (algebraMap K₀ k))) :=
    hpbX.of_iso eX.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [g])
      (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← heX_over, Iso.inv_hom_id_assoc])
      (by simp) (by simp)
  exact ⟨K₀, hK₀_cnt, H_X₀, g,
    (projQuotientInclusion (le_sup_left : H_X₀ ≤ H_I₀)).ker,
    (projQuotientInclusion (le_sup_left : H_X₀ ≤ H_1₀)).ker,
    (projQuotientInclusion (le_sup_left : H_X₀ ≤ H_2₀)).ker,
    hpb,
    comap_ker_projQuotientInclusion_eq K₀ ι H_X H_I H_X₀ H_I₀ hX_le_I le_sup_left hX_map hI_map
      hfX hpbX eX heX_fac I hH_I,
    comap_ker_projQuotientInclusion_eq K₀ ι H_X H_1 H_X₀ H_1₀ hX_le_1 le_sup_left hX_map h1_map
      hfX hpbX eX heX_fac I₁ hH_1,
    comap_ker_projQuotientInclusion_eq K₀ ι H_X H_2 H_X₀ H_2₀ hX_le_2 le_sup_left hX_map h2_map
      hfX hpbX eX heX_fac I₂ hH_2⟩

/-- Given a base-change pullback `g : X ⟶ X₀` along a field extension `K₀ →+* k` (`CharZero K₀`)
with `X₀` smooth and proper over `K₀`, and ideal sheaves `I₀, I₁₀, I₂₀` on `X₀` pulling back to
effective Cartier divisors `I, I₁, I₂` on `X` with `[L] = [I₁]⁻¹ * [I₂]` and `[I] = [L]⁻¹ ^ m`,
the divisors descend as effective Cartier divisors and `L₀ = I₁₀⁻¹ ⊗ I₂₀` descends `L` together
with semi-ampleness and `[I₀] = [L₀]⁻¹ ^ m`. -/
private lemma exists_descended_lineBundle_of_pullback {K₀ k : Type u} [Field K₀] [Field k]
    [CharZero K₀] [Algebra K₀ k] {X₀ X : Scheme.{u}}
    [Scheme.Over X₀ (Spec (.of K₀))] [Scheme.Over X (Spec (.of k))]
    [Smooth (X₀ ↘ Spec (.of K₀))] [IsProper (X₀ ↘ Spec (.of K₀))]
    {g : X ⟶ X₀}
    (hpb : IsPullback g (X ↘ Spec (.of k)) (X₀ ↘ Spec (.of K₀))
      (Spec.map (CommRingCat.ofHom (algebraMap K₀ k))))
    (L : InvertibleSheaf X) (hL : ∃ r : ℕ, 0 < r ∧ (L.npow r).IsGloballyGenerated)
    {I I₁ I₂ : X.IdealSheafData} (hI : I.IsEffectiveCartier) (hI₁ : I₁.IsEffectiveCartier)
    (hI₂ : I₂.IsEffectiveCartier)
    (hL_eq : LineBundleClass.mk L =
      (LineBundleClass.mk hI₁.toInvertibleSheaf)⁻¹ * LineBundleClass.mk hI₂.toInvertibleSheaf)
    (m : ℕ) (hIm : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ ^ m)
    {I₀ I₁₀ I₂₀ : X₀.IdealSheafData}
    (hI₀_comap : I₀.comap g = I) (hI₁₀_comap : I₁₀.comap g = I₁) (hI₂₀_comap : I₂₀.comap g = I₂) :
    ∃ (L₀ : InvertibleSheaf X₀) (hI₀ : I₀.IsEffectiveCartier),
      (∃ r : ℕ, 0 < r ∧ (L₀.npow r).IsGloballyGenerated) ∧
      Nonempty ((InvertibleSheaf.pullback g).obj L₀ ≅ L) ∧
      LineBundleClass.mk hI₀.toInvertibleSheaf = (LineBundleClass.mk L₀)⁻¹ ^ m := by
  have _ : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian (X₀ ↘ Spec (.of K₀))
  have _ : Flat (Spec.map (CommRingCat.ofHom (algebraMap K₀ k))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have _ : Flat g := MorphismProperty.of_isPullback hpb.flip inferInstance
  have _ : Surjective g :=
    MorphismProperty.of_isPullback hpb.flip ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  have hI₀ : I₀.IsEffectiveCartier := (hI₀_comap.symm ▸ hI).of_comap g
  have hI₁₀ : I₁₀.IsEffectiveCartier := (hI₁₀_comap.symm ▸ hI₁).of_comap g
  have hI₂₀ : I₂₀.IsEffectiveCartier := (hI₂₀_comap.symm ▸ hI₂).of_comap g
  let L₀ : InvertibleSheaf X₀ := hI₁₀.toInvertibleSheaf.dual.tensorProduct hI₂₀.toInvertibleSheaf
  have hL₀_mk :
      LineBundleClass.mk ((InvertibleSheaf.pullback g).obj L₀) = LineBundleClass.mk L := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
      LineBundleClass.pullback_mul, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
      hI₁₀.pullback_mk_toInvertibleSheaf (hI₁₀_comap.symm ▸ hI₁),
      hI₂₀.pullback_mk_toInvertibleSheaf (hI₂₀_comap.symm ▸ hI₂),
      LineBundleClass.mk_toInvertibleSheaf_congr _ hI₁ hI₁₀_comap,
      LineBundleClass.mk_toInvertibleSheaf_congr _ hI₂ hI₂₀_comap, hL_eq]
  have hL₀_iso : Nonempty ((InvertibleSheaf.pullback g).obj L₀ ≅ L) :=
    (LineBundleClass.mk_eq_mk_iff.mp hL₀_mk).map fun e ↦
      ObjectProperty.isoMk (SheafOfModules.isInvertible X) e
  have _ : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace (X₀ ↘ Spec (.of K₀))
  have _ : QuasiSeparatedSpace X₀ := quasiSeparatedSpace_of_quasiSeparated (X₀ ↘ Spec (.of K₀))
  have hL₀_sa : ∃ r : ℕ, 0 < r ∧ (L₀.npow r).IsGloballyGenerated := by
    obtain ⟨r, hr, hLr⟩ := hL
    refine ⟨r, hr, isGloballyGenerated_of_pullback_isPullback hpb ?_⟩
    have hr_mk : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj (L₀.npow r)) =
        LineBundleClass.mk (L.npow r) := by
      rw [← LineBundleClass.pullback_mk, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
        ← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply,
        LineBundleClass.pullback_mk, hL₀_mk]
    obtain ⟨er⟩ := LineBundleClass.mk_eq_mk_iff.mp hr_mk
    exact (InvertibleSheaf.isGloballyGenerated_iff_of_iso er).mpr hLr
  have hI₀_eq : LineBundleClass.mk hI₀.toInvertibleSheaf = (LineBundleClass.mk L₀)⁻¹ ^ m := by
    have hprod_one : LineBundleClass.mk (hI₀.toInvertibleSheaf.tensorProduct (L₀.npow m)) = 1 := by
      refine lineBundleClass_eq_one_of_pullback_isPullback hpb _ ?_
      rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
        LineBundleClass.pullback_mul, hI₀.pullback_mk_toInvertibleSheaf (hI₀_comap.symm ▸ hI),
        LineBundleClass.mk_toInvertibleSheaf_congr _ hI hI₀_comap, InvertibleSheaf.mk_npow,
        ← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply,
        LineBundleClass.pullback_mk, hL₀_mk, hIm, inv_pow, inv_mul_cancel]
    rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow] at hprod_one
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left hprod_one
  exact ⟨L₀, hI₀, hL₀_sa, hL₀_iso, hI₀_eq⟩

/-- **Countable-subfield descent for smooth projective data**: any smooth projective `k`-scheme
`X` of relative dimension `d` (over `CharZero k`) together with a semi-ample invertible sheaf `L`
and an effective Cartier divisor `I` with `[I] = [L]⁻¹ ^ m` descends to a countable subfield
`K₀ ⊆ k`, with `X₀ = Proj H_X⁰.quotientGrading` smooth of relative dimension `d` and projective
over `K₀`, `L₀` semi-ample, and `I₀` effective Cartier with `[I₀] = [L₀]⁻¹ ^ m`. -/
theorem exists_countable_descent_of_isProjectiveOver (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] {d : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (L : InvertibleSheaf X) (hL : ∃ r : ℕ, 0 < r ∧ (L.npow r).IsGloballyGenerated)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) (m : ℕ)
    (hIm : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ ^ m) :
    ∃ (K₀ : Subfield k) (_ : Countable K₀) (n : ℕ)
      (H_X₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K₀))
      (g : X ⟶ Proj H_X₀.quotientGrading)
      (L₀ : InvertibleSheaf (Proj H_X₀.quotientGrading))
      (I₀ : (Proj H_X₀.quotientGrading).IdealSheafData)
      (hI₀ : I₀.IsEffectiveCartier),
      IsPullback g (X ↘ Spec (.of k)) (Proj H_X₀.quotientGrading ↘ Spec (.of K₀))
        (Spec.map (CommRingCat.ofHom (algebraMap K₀ k))) ∧
      SmoothOfRelativeDimension d (Proj H_X₀.quotientGrading ↘ Spec (.of K₀)) ∧
      (∃ r : ℕ, 0 < r ∧ (L₀.npow r).IsGloballyGenerated) ∧
      Nonempty ((InvertibleSheaf.pullback g).obj L₀ ≅ L) ∧
      I₀.comap g = I ∧
      LineBundleClass.mk hI₀.toInvertibleSheaf = (LineBundleClass.mk L₀)⁻¹ ^ m := by
  have _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  obtain ⟨n, ι, hι_cl, hι_over⟩ := exists_closedImmersion_projectiveSpace k (X := X)
  obtain ⟨I₁, I₂, hI₁, hI₂, hL_eq⟩ := exists_effectiveCartier_pair_of_isProjectiveOver k ι L
  obtain ⟨K₀, hK₀_cnt, H_X₀, g, I₀, I₁₀, I₂₀, hpb, hI₀_comap, hI₁₀_comap, hI₂₀_comap⟩ :=
    exists_countable_descent_three_ideals k ι I I₁ I₂
  have hSm₀ : SmoothOfRelativeDimension d (Proj H_X₀.quotientGrading ↘ Spec (.of K₀)) :=
    smoothOfRelativeDimension_of_pullback_isPullback hpb d
  have _ := SmoothOfRelativeDimension.smooth d (Proj H_X₀.quotientGrading ↘ Spec (.of K₀))
  obtain ⟨L₀, hI₀, hL₀_sa, hL₀_iso, hI₀_eq⟩ := exists_descended_lineBundle_of_pullback hpb L hL
    hI hI₁ hI₂ hL_eq m hIm hI₀_comap hI₁₀_comap hI₂₀_comap
  exact ⟨K₀, hK₀_cnt, n, H_X₀, g, L₀, I₀, hI₀, hpb, hSm₀, hL₀_sa, hL₀_iso, hI₀_comap, hI₀_eq⟩

end CountableDescent

/-! ### Section 3: The Lefschetz Principle for Kollár's Injectivity Theorem -/

section KollarLefschetz

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Base-change transfer from a universal field `C` back to a model `Proj H_X₀.quotientGrading`
over a subfield `K₀` along an embedding `φ : K₀ →+* C`. -/
private lemma kollar_injectivity_of_embedding_projQuotient {K₀ C : Type u} [Field K₀] [Field C]
    (φ : K₀ →+* C) {n d m : ℕ} (hm : 0 < m)
    (H_X₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K₀))
    [SmoothOfRelativeDimension d (Proj H_X₀.quotientGrading ↘ Spec (.of K₀))]
    (L₀ : InvertibleSheaf (Proj H_X₀.quotientGrading))
    (hL₀_sa : ∃ r : ℕ, 0 < r ∧ (L₀.npow r).IsGloballyGenerated)
    (I₀ : (Proj H_X₀.quotientGrading).IdealSheafData) (hI₀ : I₀.IsEffectiveCartier)
    (hI₀_eq : LineBundleClass.mk hI₀.toInvertibleSheaf = (LineBundleClass.mk L₀)⁻¹ ^ m)
    (q : ℕ)
    (hC : ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of C))]
      [SmoothOfRelativeDimension d (Y ↘ Spec (.of C))] [Y.IsProjectiveOver C]
      (M : InvertibleSheaf Y), (∃ r : ℕ, 0 < r ∧ (M.npow r).IsGloballyGenerated) →
      ∀ (D : Y.IdealSheafData) (hD : D.IsEffectiveCartier) (m : ℕ), 0 < m →
      LineBundleClass.mk hD.toInvertibleSheaf = (LineBundleClass.mk M)⁻¹ ^ m →
      let +zeta _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of C))
      Function.Injective ((cohomologyFunctor Y q).map
        (D.effectiveCartierTensorComplex
          ((canonicalSheaf C Y).obj ⊗ (M.tensorProduct hD.toInvertibleSheaf.dual).obj)).f)) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (Proj H_X₀.quotientGrading ↘ Spec (.of K₀))
    Function.Injective ((cohomologyFunctor (Proj H_X₀.quotientGrading) q).map
      (I₀.effectiveCartierTensorComplex
        ((canonicalSheaf K₀ (Proj H_X₀.quotientGrading)).obj ⊗
          (L₀.tensorProduct hI₀.toInvertibleSheaf.dual).obj)).f) := by
  let _ : Algebra K₀ C := φ.toAlgebra
  let H_XC := mapHomogeneousIdeal φ H_X₀
  obtain ⟨hfC, hpb₂⟩ := isPullback_projQuotient_of_map H_X₀ H_XC rfl
  let g₂ := Proj.map _ hfC
  have _ : SmoothOfRelativeDimension d (Proj H_XC.quotientGrading ↘ Spec (.of C)) :=
    MorphismProperty.of_isPullback hpb₂ inferInstance
  have _ : Flat (Spec.map (CommRingCat.ofHom (algebraMap K₀ C))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have _ : Flat g₂ := MorphismProperty.of_isPullback hpb₂.flip inferInstance
  have hI_C : (I₀.comap g₂).IsEffectiveCartier := hI₀.comap g₂
  have hL_C_sa :
      ∃ r : ℕ, 0 < r ∧ (((InvertibleSheaf.pullback g₂).obj L₀).npow r).IsGloballyGenerated := by
    obtain ⟨r, hr, hLr⟩ := hL₀_sa
    refine ⟨r, hr, ?_⟩
    have hr_mk : LineBundleClass.mk (((InvertibleSheaf.pullback g₂).obj L₀).npow r) =
        LineBundleClass.mk ((InvertibleSheaf.pullback g₂).obj (L₀.npow r)) := by
      rw [InvertibleSheaf.mk_npow, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
        InvertibleSheaf.mk_npow, ← LineBundleClass.pullbackHom_apply,
        ← LineBundleClass.pullbackHom_apply, map_pow]
    obtain ⟨er⟩ := LineBundleClass.mk_eq_mk_iff.mp hr_mk
    exact (InvertibleSheaf.isGloballyGenerated_iff_of_iso er).mpr
      (isGloballyGenerated_pullback g₂ hLr)
  have hI_C_eq : LineBundleClass.mk hI_C.toInvertibleSheaf =
      (LineBundleClass.mk ((InvertibleSheaf.pullback g₂).obj L₀))⁻¹ ^ m := by
    rw [← hI₀.pullback_mk_toInvertibleSheaf hI_C, hI₀_eq, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullbackHom_apply, map_pow, map_inv, LineBundleClass.pullbackHom_apply]
  have hInjC := hC (Proj H_XC.quotientGrading) ((InvertibleSheaf.pullback g₂).obj L₀) hL_C_sa
    (I₀.comap g₂) hI_C m hm hI_C_eq
  exact (kollar_injectivity_of_fieldEmbedding (d := d) hpb₂ L₀ I₀ hI₀ q).mpr hInjC


/-- Transport injectivity of the effective Cartier cohomology map along equality of divisors and
an isomorphism of line bundles. -/
private lemma injective_cohomologyMap_of_iso_and_eq {X : Scheme.{u}}
    (ω : X.Modules) (L₁ L₂ : InvertibleSheaf X) (eL : L₁ ≅ L₂)
    {D₁ D₂ : X.IdealSheafData} (hD₁ : D₁.IsEffectiveCartier) (hD₂ : D₂.IsEffectiveCartier)
    (hD_eq : D₁ = D₂) (q : ℕ)
    (hInj : Function.Injective ((cohomologyFunctor X q).map
      (D₁.effectiveCartierTensorComplex
        (ω ⊗ (L₁.tensorProduct hD₁.toInvertibleSheaf.dual).obj)).f)) :
    Function.Injective ((cohomologyFunctor X q).map
      (D₂.effectiveCartierTensorComplex
        (ω ⊗ (L₂.tensorProduct hD₂.toInvertibleSheaf.dual).obj)).f) := by
  subst hD_eq
  have hmk_eq : LineBundleClass.mk (L₁.tensorProduct hD₁.toInvertibleSheaf.dual) =
      LineBundleClass.mk (L₂.tensorProduct hD₁.toInvertibleSheaf.dual) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
      LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible X).ι.mapIso eL⟩]
  obtain ⟨eF⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_eq
  exact injective_cohomologyMap_effectiveCartierTensorComplex_of_iso D₁
    (whiskerLeftIso ω eF.symm) q hInj

private lemma kollar_injectivity_of_descent_data {K₀ k : Type u} [Field K₀] [Field k]
    [Algebra K₀ k] {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] {n d : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (H_X₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K₀))
    [SmoothOfRelativeDimension d (Proj H_X₀.quotientGrading ↘ Spec (.of K₀))]
    {g₁ : X ⟶ Proj H_X₀.quotientGrading}
    (hpb₁ : IsPullback g₁ (X ↘ Spec (.of k)) (Proj H_X₀.quotientGrading ↘ Spec (.of K₀))
      (Spec.map (CommRingCat.ofHom (algebraMap K₀ k))))
    (L₀ : InvertibleSheaf (Proj H_X₀.quotientGrading)) (L : InvertibleSheaf X)
    (eL : (InvertibleSheaf.pullback g₁).obj L₀ ≅ L)
    (I₀ : (Proj H_X₀.quotientGrading).IdealSheafData) (hI₀ : I₀.IsEffectiveCartier)
    (D : X.IdealSheafData) (hD : D.IsEffectiveCartier) (hI₀_comap : I₀.comap g₁ = D) (q : ℕ)
    (hInj₀ :
      let +zeta _ :=
        SmoothOfRelativeDimension.smooth d (Proj H_X₀.quotientGrading ↘ Spec (.of K₀))
      Function.Injective ((cohomologyFunctor (Proj H_X₀.quotientGrading) q).map
        (I₀.effectiveCartierTensorComplex
          ((canonicalSheaf K₀ (Proj H_X₀.quotientGrading)).obj ⊗
            (L₀.tensorProduct hI₀.toInvertibleSheaf.dual).obj)).f)) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Function.Injective ((cohomologyFunctor X q).map
      (D.effectiveCartierTensorComplex
        ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hD.toInvertibleSheaf.dual).obj)).f) := by
  have _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  have hInj₁ := (kollar_injectivity_of_fieldEmbedding (d := d) hpb₁ L₀ I₀ hI₀ q).mp hInj₀
  have _ : Flat (Spec.map (CommRingCat.ofHom (algebraMap K₀ k))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have _ : Flat g₁ := MorphismProperty.of_isPullback hpb₁.flip inferInstance
  exact injective_cohomologyMap_of_iso_and_eq (canonicalSheaf k X).obj _ L eL
    (hI₀.comap g₁) hD hI₀_comap q hInj₁

/-- **Abstract Lefschetz principle for Kollár's injectivity theorem**: if Kollár injectivity holds
over a fixed field `C : Type u` into which every countable characteristic-zero field of universe `u`
embeds (for `D ∈ |m M|`), then Kollár injectivity holds over every characteristic-zero field
`k : Type u` (for all dominated effective Cartier divisors `[I] * [J] = [L]⁻¹ ^ m`). -/
theorem kollar_injectivity_of_universalField {C : Type u} [Field C]
    (hEmb : ∀ (K₀ : Type u) [Field K₀] [CharZero K₀] [Countable K₀], Nonempty (K₀ →+* C))
    (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] {d : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (L : InvertibleSheaf X) (hL : ∃ r : ℕ, 0 < r ∧ (L.npow r).IsGloballyGenerated)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (hDom : ∃ (m : ℕ) (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier),
      0 < m ∧
        LineBundleClass.mk hI.toInvertibleSheaf * LineBundleClass.mk hJ.toInvertibleSheaf =
          (LineBundleClass.mk L)⁻¹ ^ m)
    (q : ℕ)
    (hC : ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of C))]
      [SmoothOfRelativeDimension d (Y ↘ Spec (.of C))] [Y.IsProjectiveOver C]
      (M : InvertibleSheaf Y), (∃ r : ℕ, 0 < r ∧ (M.npow r).IsGloballyGenerated) →
      ∀ (D : Y.IdealSheafData) (hD : D.IsEffectiveCartier) (m : ℕ), 0 < m →
      LineBundleClass.mk hD.toInvertibleSheaf = (LineBundleClass.mk M)⁻¹ ^ m →
      let +zeta _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of C))
      Function.Injective ((cohomologyFunctor Y q).map
        (D.effectiveCartierTensorComplex
          ((canonicalSheaf C Y).obj ⊗ (M.tensorProduct hD.toInvertibleSheaf.dual).obj)).f)) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Function.Injective ((cohomologyFunctor X q).map
      (I.effectiveCartierTensorComplex
        ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f) := by
  have _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  obtain ⟨m, J, hJ, hm, hmul⟩ := hDom
  refine injective_cohomologyMap_effectiveCartierTensorComplex_of_mul
    (canonicalSheaf k X).obj L I J hI hJ q ?_
  let hIJ := TauCeti.isEffectiveCartier_mul hI hJ
  have hIJ_eq : LineBundleClass.mk hIJ.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ ^ m := by
    rw [LineBundleClass.mk_toInvertibleSheaf_mul hI hJ, hmul]
  obtain ⟨K₀, hK₀_cnt, n, H_X₀, g₁, L₀, I₀, hI₀, hpb₁, hSm₀, hL₀_sa, ⟨eL⟩, hI₀_comap, hI₀_eq⟩ :=
    exists_countable_descent_of_isProjectiveOver (d := d) k L hL (I * J) hIJ m hIJ_eq
  obtain ⟨φ⟩ := hEmb K₀
  exact kollar_injectivity_of_descent_data (d := d) H_X₀ hpb₁ L₀ L eL I₀ hI₀ (I * J) hIJ hI₀_comap
    q (kollar_injectivity_of_embedding_projQuotient φ hm H_X₀ L₀ hL₀_sa I₀ hI₀ hI₀_eq q hC)

/-- **Lefschetz principle for Kollár's injectivity theorem (over `ℂ : Type 0`)**: Kollár
injectivity over `ℂ` for smooth projective `ℂ`-schemes and divisors `D ∈ |m M|` implies Kollár
injectivity over every characteristic-zero field `k : Type 0` for all dominated effective Cartier
divisors `[I] * [J] = [L]⁻¹ ^ m`. -/
theorem kollar_injectivity_of_complex (k : Type 0) [Field k] [CharZero k]
    {X : Scheme.{0}} [Scheme.Over X (Spec (.of k))] {d : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (L : InvertibleSheaf X) (hL : ∃ r : ℕ, 0 < r ∧ (L.npow r).IsGloballyGenerated)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (hDom : ∃ (m : ℕ) (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier),
      0 < m ∧
        LineBundleClass.mk hI.toInvertibleSheaf * LineBundleClass.mk hJ.toInvertibleSheaf =
          (LineBundleClass.mk L)⁻¹ ^ m)
    (q : ℕ)
    (hC : ∀ (Y : Scheme.{0}) [Scheme.Over Y (Spec (.of ℂ))]
      [SmoothOfRelativeDimension d (Y ↘ Spec (.of ℂ))] [Y.IsProjectiveOver ℂ]
      (M : InvertibleSheaf Y), (∃ r : ℕ, 0 < r ∧ (M.npow r).IsGloballyGenerated) →
      ∀ (D : Y.IdealSheafData) (hD : D.IsEffectiveCartier) (m : ℕ), 0 < m →
      LineBundleClass.mk hD.toInvertibleSheaf = (LineBundleClass.mk M)⁻¹ ^ m →
      let +zeta _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of ℂ))
      Function.Injective ((cohomologyFunctor Y q).map
        (D.effectiveCartierTensorComplex
          ((canonicalSheaf ℂ Y).obj ⊗ (M.tensorProduct hD.toInvertibleSheaf.dual).obj)).f)) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Function.Injective ((cohomologyFunctor X q).map
      (I.effectiveCartierTensorComplex
        ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f) :=
  kollar_injectivity_of_universalField (C := ℂ)
    (fun K₀ _ _ _ ↦ exists_ringHom_complex_of_countable K₀) k L hL I hI hDom q hC

/-- Every countable characteristic-zero field `K : Type u` embeds into `ULift.{u} ℂ`. -/
theorem exists_ringHom_uliftComplex_of_countable (K : Type u) [Field K] [CharZero K]
    [Countable K] : Nonempty (K →+* ULift.{u} ℂ) := by
  let e : Shrink.{0} K ≃ K := (equivShrink.{0} K).symm
  let _ : Field (Shrink.{0} K) := e.field
  let eRing : Shrink.{0} K ≃+* K :=
    { toEquiv := e
      map_mul' := fun x y ↦ by
        change e (e.symm (e x * e y)) = e x * e y
        exact e.apply_symm_apply _
      map_add' := fun x y ↦ by
        change e (e.symm (e x + e y)) = e x + e y
        exact e.apply_symm_apply _ }
  have _ : CharZero (Shrink.{0} K) :=
    ⟨fun m n h ↦ Nat.cast_injective (R := K) (by
      have h' := congrArg eRing h
      simpa only [map_natCast] using h')⟩
  have _ : Countable (Shrink.{0} K) := Function.Injective.countable e.injective
  obtain ⟨ψ⟩ := exists_ringHom_complex_of_countable (Shrink.{0} K)
  exact ⟨ULift.ringEquiv.symm.toRingHom.comp (ψ.comp eRing.symm.toRingHom)⟩

/-- **Universe-polymorphic Lefschetz principle for Kollár's injectivity theorem**: Kollár
injectivity over `ULift.{u} ℂ` for divisors `D ∈ |m M|` implies Kollár injectivity over every
characteristic-zero field `k : Type u` for all dominated effective Cartier divisors. -/
theorem kollar_injectivity_of_uliftComplex (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] {d : ℕ}
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (L : InvertibleSheaf X) (hL : ∃ r : ℕ, 0 < r ∧ (L.npow r).IsGloballyGenerated)
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    (hDom : ∃ (m : ℕ) (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier),
      0 < m ∧
        LineBundleClass.mk hI.toInvertibleSheaf * LineBundleClass.mk hJ.toInvertibleSheaf =
          (LineBundleClass.mk L)⁻¹ ^ m)
    (q : ℕ)
    (hC : ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of (ULift.{u} ℂ)))]
      [SmoothOfRelativeDimension d (Y ↘ Spec (.of (ULift.{u} ℂ)))]
      [Y.IsProjectiveOver (ULift.{u} ℂ)]
      (M : InvertibleSheaf Y), (∃ r : ℕ, 0 < r ∧ (M.npow r).IsGloballyGenerated) →
      ∀ (D : Y.IdealSheafData) (hD : D.IsEffectiveCartier) (m : ℕ), 0 < m →
      LineBundleClass.mk hD.toInvertibleSheaf = (LineBundleClass.mk M)⁻¹ ^ m →
      let +zeta _ := SmoothOfRelativeDimension.smooth d (Y ↘ Spec (.of (ULift.{u} ℂ)))
      Function.Injective ((cohomologyFunctor Y q).map
        (D.effectiveCartierTensorComplex
          ((canonicalSheaf (ULift.{u} ℂ) Y).obj ⊗
            (M.tensorProduct hD.toInvertibleSheaf.dual).obj)).f)) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Function.Injective ((cohomologyFunctor X q).map
      (I.effectiveCartierTensorComplex
        ((canonicalSheaf k X).obj ⊗ (L.tensorProduct hI.toInvertibleSheaf.dual).obj)).f) :=
  kollar_injectivity_of_universalField (C := ULift.{u} ℂ)
    (fun K₀ _ _ _ ↦ exists_ringHom_uliftComplex_of_countable K₀) k L hL I hI hDom q hC

end KollarLefschetz

end AlgebraicGeometry.Kollar
