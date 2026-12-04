/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.EtaleDomain
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

/-!
# Ferrand Shrinking, Quotient Pullbacks, and Local Lifting Helpers

This module provides affine-patching, shrinking, local-lifting, and closed-quotient gluing
infrastructure for étale morphisms of schemes, proved purely under standard Lean axioms:

1. **Quotient pullback, flat fiber-product, domain-transfer, and localization helpers**:
   base change along closed immersions (`isPullback_Spec_quotient_ideal`), universal homeomorphism
   and finiteness preservation, flat fiber products (`flat_fiberProduct_of_quotient_inf_eq_bot`),
   reduced domain transfer (`isDomain_of_reduced_uh_domain`), and `pbLiftTensor` localization maps.
2. **Ferrand's common-affine-open shrinking lemma** (`ferrand_shrink_common_open`, Ferrand
   Lemme 5.2): shrinking étale neighborhoods over `Spec R₁` and `Spec R₂` to matching affine
   charts over `Spec R₀`.
3. **Local lifting along `Localization.Away a`** (`localizationAwayEquivQuotient`,
   `isPullback_Spec_localizationAway`, `local_lift_away_categorical`,
   `local_lift_away_of_mul_eq_zero`): lifting étale neighborhoods when `a * b = 0` from the
   quotient `R ⧸ span {b}`.
4. **Non-domain closed-quotient gluing** (`nondomain_build_glue_hom`): gluing compatible ring maps
   on closed quotients `S ⧸ J₁` and `S ⧸ J₂` with `J₁ ⊓ J₂ = ⊥` and `J₀ = J₁ ⊔ J₂` into an
   `S`-algebra map `C →ₐ[S] S ⊗[R] B`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite TensorProduct
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-! ### 1. Quotient Pullback, Flat Fiber-Product, Domain-Transfer, and Localization Helpers -/

section QuotientAndDomainHelpers

/-- If `R₁ → R₀` is surjective, then `A₁ → R₀ ⊗[R₁] A₁` (`a ↦ 1 ⊗ₜ a`) is surjective. -/
lemma includeRight_surjective_of_surjective {R₁ R₀ A₁ : Type u}
    [CommRing R₁] [CommRing R₀] [CommRing A₁] [Algebra R₁ R₀] [Algebra R₁ A₁]
    (hsurj : Function.Surjective (algebraMap R₁ R₀)) :
    Function.Surjective
      (Algebra.TensorProduct.includeRight (R := R₁) (A := R₀) (B := A₁)) := by
  intro x
  refine TensorProduct.inductionOn x (fun r₀ a ↦ ?_) (fun u v ⟨au, hau⟩ ⟨av, hav⟩ ↦
    ⟨au + av, by rw [map_add, hau, hav]⟩)
  obtain ⟨r₁, rfl⟩ := hsurj r₀
  refine ⟨algebraMap R₁ A₁ r₁ * a, ?_⟩
  change (1 : R₀) ⊗ₜ[R₁] (algebraMap R₁ A₁ r₁ * a) = algebraMap R₁ R₀ r₁ ⊗ₜ[R₁] a
  rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    Algebra.algebraMap_eq_smul_one]

/-- Base-changing `Spec S ⟶ Spec R` along `Spec (R ⧸ I) ⟶ Spec R` yields
`Spec (S ⧸ I·S) ⟶ Spec (R ⧸ I)`. -/
lemma isPullback_Spec_quotient_ideal (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal R) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap R S)))))
      (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) (S ⧸ I.map (algebraMap R S)))))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  let J := I.map (algebraMap R S)
  let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let p₁ : Spec (.of (R ⧸ I)) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let q₂ : Spec (.of (S ⧸ J)) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  let f₀ : Spec (.of (S ⧸ J)) ⟶ Spec (.of (R ⧸ I)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) (S ⧸ J)))
  let eRing : CommRingCat.of (S ⧸ J) ≅ CommRingCat.of (S ⊗[R] (R ⧸ I)) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).toRingEquiv.toCommRingCatIso
  let ePB : pullback f p₁ ≅ Spec (.of (S ⧸ J)) :=
    pullbackSpecIso R S (R ⧸ I) ≪≫ Scheme.Spec.mapIso eRing.op
  have hfst : ePB.hom ≫ q₂ = pullback.fst f p₁ := by
    dsimp only [ePB, Iso.trans_hom, Functor.mapIso_hom]
    rw [Category.assoc]
    change (pullbackSpecIso R S (R ⧸ I)).hom ≫ (Spec.map eRing.hom ≫ q₂) = pullback.fst f p₁
    rw [← Spec.map_comp]
    have hring :
        CommRingCat.ofHom (R := CommRingCat.of S) (S := CommRingCat.of (S ⊗[R] (R ⧸ I)))
          (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := S) (B := R ⧸ I)).toRingHom =
        CommRingCat.ofHom (Ideal.Quotient.mk J) ≫ eRing.hom := by
      apply CommRingCat.hom_ext
      ext s
      rfl
    rw [← hring]
    exact pullbackSpecIso_hom_fst R S (R ⧸ I)
  have hsnd : ePB.hom ≫ f₀ = pullback.snd f p₁ := by
    dsimp only [ePB, Iso.trans_hom, Functor.mapIso_hom]
    rw [Category.assoc]
    change (pullbackSpecIso R S (R ⧸ I)).hom ≫ (Spec.map eRing.hom ≫ f₀) = pullback.snd f p₁
    rw [← Spec.map_comp]
    have hring :
        CommRingCat.ofHom (R := CommRingCat.of (R ⧸ I)) (S := CommRingCat.of (S ⊗[R] (R ⧸ I)))
          (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := R ⧸ I)).toRingHom =
        CommRingCat.ofHom (algebraMap (R ⧸ I) (S ⧸ J)) ≫ eRing.hom := by
      apply CommRingCat.hom_ext
      ext x
      change (1 : S) ⊗ₜ[R] Ideal.Quotient.mk I x =
        (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I)
          (Ideal.Quotient.mk J (algebraMap R S x))
      rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    rw [← hring]
    exact pullbackSpecIso_hom_snd R S (R ⧸ I)
  exact IsPullback.of_iso (IsPullback.of_hasPullback f p₁) ePB (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simpa using hfst.symm) (by simpa using hsnd.symm) (by simp [f]) (by simp [p₁])

/-- Quotienting a universal homeomorphism `Spec S ⟶ Spec R` by an ideal `I` of `R` preserves
being a universal homeomorphism. -/
lemma isUniversalHomeomorphism_Spec_quotient_ideal (R S : Type u) [CommRing R]
    [CommRing S] [Algebra R S]
    [IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R S)))] (I : Ideal R) :
    IsUniversalHomeomorphism
      (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) (S ⧸ I.map (algebraMap R S))))) :=
  MorphismProperty.of_isPullback (isPullback_Spec_quotient_ideal R S I) inferInstance

/-- If `S` is a finite `R`-module, then `S ⧸ I·S` is a finite `(R ⧸ I)`-module. -/
lemma moduleFinite_quotient_ideal (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] (I : Ideal R) :
    Module.Finite (R ⧸ I) (S ⧸ I.map (algebraMap R S)) := by
  have _ : Module.Finite (R ⧸ I) ((R ⧸ I) ⊗[R] S) := inferInstance
  exact Module.Finite.equiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).symm.toLinearEquiv

/-- If `J₁ ⊓ J₂ = ⊥` in `S` and `D` is a flat `S`-algebra, then `D` is the fiber product of
`(S ⧸ J₁) ⊗[S] D` and `(S ⧸ J₂) ⊗[S] D` over `(S ⧸ (J₁ ⊔ J₂)) ⊗[S] D`. -/
lemma flat_fiberProduct_of_quotient_inf_eq_bot {S D : Type u} [CommRing S] [CommRing D]
    [Algebra S D] [Module.Flat S D] {J₁ J₂ J₀ : Ideal S} (hinf : J₁ ⊓ J₂ = ⊥)
    (hsup : J₀ = J₁ ⊔ J₂) :
    let S₁ := S ⧸ J₁
    let S₂ := S ⧸ J₂
    let S₀ := S ⧸ J₀
    let π₁ : D →ₐ[S] S₁ ⊗[S] D := Algebra.TensorProduct.includeRight
    let π₂ : D →ₐ[S] S₂ ⊗[S] D := Algebra.TensorProduct.includeRight
    let q₁ : S₁ ⊗[S] D →ₐ[S] S₀ ⊗[S] D :=
      Algebra.TensorProduct.map
        (Ideal.Quotient.factorₐ S (hsup ▸ (le_sup_left : J₁ ≤ J₁ ⊔ J₂))) (AlgHom.id S D)
    let q₂ : S₂ ⊗[S] D →ₐ[S] S₀ ⊗[S] D :=
      Algebra.TensorProduct.map
        (Ideal.Quotient.factorₐ S (hsup ▸ (le_sup_right : J₂ ≤ J₁ ⊔ J₂))) (AlgHom.id S D)
    (∀ d₁ d₂ : D, π₁ d₁ = π₁ d₂ → π₂ d₁ = π₂ d₂ → d₁ = d₂) ∧
    (∀ (y₁ : S₁ ⊗[S] D) (y₂ : S₂ ⊗[S] D), q₁ y₁ = q₂ y₂ →
      ∃ d : D, π₁ d = y₁ ∧ π₂ d = y₂) := by
  subst hsup
  intro S₁ S₂ S₀ π₁ π₂ q₁ q₂
  let f₁ : S →ₗ[S] S₁ := (Ideal.Quotient.mkₐ S J₁).toLinearMap
  let f₂ : S →ₗ[S] S₂ := (Ideal.Quotient.mkₐ S J₂).toLinearMap
  let g₁ : S₁ →ₗ[S] S₀ := (Ideal.Quotient.factorₐ S (le_sup_left : J₁ ≤ J₁ ⊔ J₂)).toLinearMap
  let g₂ : S₂ →ₗ[S] S₀ := (Ideal.Quotient.factorₐ S (le_sup_right : J₂ ≤ J₁ ⊔ J₂)).toLinearMap
  let α : S →ₗ[S] S₁ × S₂ := f₁.prod f₂
  let β : S₁ × S₂ →ₗ[S] S₀ := g₁.coprod (-g₂)
  have hα_inj : Function.Injective α := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    have h1 : s ∈ J₁ := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hs)
    have h2 : s ∈ J₂ := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd hs)
    exact Ideal.mem_bot.mp (hinf ▸ Ideal.mem_inf.mpr ⟨h1, h2⟩)
  have hαβ : Function.Exact α β := by
    intro ⟨s₁, s₂⟩
    simp only [Set.mem_range]
    constructor
    · intro hker
      obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective s₁
      obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective s₂
      have hdiff : Ideal.Quotient.mk (J₁ ⊔ J₂) (x₁ - x₂) = 0 := by
        rw [map_sub, sub_eq_add_neg]
        dsimp only [β, g₁, g₂, LinearMap.coprod_apply, LinearMap.neg_apply,
          AlgHom.toLinearMap_apply] at hker
        rw [Ideal.Quotient.factorₐ_apply_mk, Ideal.Quotient.factorₐ_apply_mk] at hker
        exact hker
      have hmem : x₁ - x₂ ∈ J₁ ⊔ J₂ := Ideal.Quotient.eq_zero_iff_mem.mp hdiff
      obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := Submodule.mem_sup.mp hmem
      refine ⟨x₁ - u₁, Prod.ext ?_ ?_⟩
      · change Ideal.Quotient.mk J₁ (x₁ - u₁) = Ideal.Quotient.mk J₁ x₁
        rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hu₁, sub_zero]
      · have hx2 : x₁ - u₁ = x₂ + u₂ := by
          calc x₁ - u₁ = (x₁ - x₂) - u₁ + x₂ := by ring
            _ = (u₁ + u₂) - u₁ + x₂ := by rw [← hu_eq]
            _ = x₂ + u₂ := by ring
        change Ideal.Quotient.mk J₂ (x₁ - u₁) = Ideal.Quotient.mk J₂ x₂
        rw [hx2, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu₂, add_zero]
    · rintro ⟨s, hs⟩
      rw [← hs]
      dsimp only [α, β, f₁, f₂, g₁, g₂, LinearMap.prod_apply, LinearMap.coprod_apply,
        LinearMap.neg_apply, AlgHom.toLinearMap_apply]
      change Ideal.Quotient.factorₐ S (le_sup_left : J₁ ≤ J₁ ⊔ J₂) (Ideal.Quotient.mk J₁ s) +
        -(Ideal.Quotient.factorₐ S (le_sup_right : J₂ ≤ J₁ ⊔ J₂) (Ideal.Quotient.mk J₂ s)) = 0
      rw [Ideal.Quotient.factorₐ_apply_mk, Ideal.Quotient.factorₐ_apply_mk, add_neg_cancel]
  have hαD_inj : Function.Injective (α.rTensor D) :=
    Module.Flat.rTensor_preserves_injective_linearMap α hα_inj
  have hαβD : Function.Exact (α.rTensor D) (β.rTensor D) :=
    Module.Flat.rTensor_exact D hαβ
  let eL : S ⊗[S] D ≃ₗ[S] D := TensorProduct.lid S D
  let eP : (S₁ × S₂) ⊗[S] D ≃ₗ[S] (S₁ ⊗[S] D) × (S₂ ⊗[S] D) := TensorProduct.prodLeft S S S₁ S₂ D
  have heP_α : ∀ d : D, eP (α.rTensor D (1 ⊗ₜ[S] d)) = (π₁ d, π₂ d) := fun d ↦ by
    simp only [eP, α, f₁, f₂, π₁, π₂, LinearMap.rTensor_tmul, LinearMap.prod_apply]
    rfl
  have hβ_eP : ∀ z : (S₁ × S₂) ⊗[S] D, β.rTensor D z = q₁ (eP z).1 - q₂ (eP z).2 := fun z ↦ by
    refine TensorProduct.inductionOn z (fun ⟨s₁, s₂⟩ d ↦ ?_) (fun u v hu hv ↦ by
      simp only [map_add, Prod.fst_add, Prod.snd_add, hu, hv]; abel)
    simp only [eP, β, g₁, g₂, q₁, q₂, LinearMap.rTensor_tmul, LinearMap.coprod_apply,
      LinearMap.neg_apply, TensorProduct.prodLeft_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, AlgHom.toLinearMap_apply]
    rw [← sub_eq_add_neg, TensorProduct.sub_tmul]
  constructor
  · intro d₁ d₂ h1 h2
    have hEq : α.rTensor D (1 ⊗ₜ[S] d₁) = α.rTensor D (1 ⊗ₜ[S] d₂) := by
      apply eP.injective
      rw [heP_α, heP_α, h1, h2]
    have ht := hαD_inj hEq
    simpa [eL] using congrArg eL ht
  · intro y₁ y₂ hq
    let z : (S₁ × S₂) ⊗[S] D := eP.symm (y₁, y₂)
    have hker : β.rTensor D z = 0 := by
      rw [hβ_eP]
      simp [z, hq]
    obtain ⟨t, ht⟩ := (hαβD z).mp hker
    refine ⟨eL t, ?_⟩
    have ht_eq : t = (1 : S) ⊗ₜ[S] eL t := by
      apply eL.injective
      simp [eL]
    have hprod : (π₁ (eL t), π₂ (eL t)) = (y₁, y₂) := by
      rw [← heP_α, ← ht_eq, ht]
      simp [z]
    exact ⟨congrArg Prod.fst hprod, congrArg Prod.snd hprod⟩

/-- If `Spec S ⟶ Spec R` is a universal homeomorphism with `R` a domain and `S` reduced, then `S`
is a domain. -/
lemma isDomain_of_reduced_uh_domain {R S : Type u} [CommRing R] [CommRing S]
    [IsDomain R] [_root_.IsReduced S] [Algebra R S]
    (huh : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    IsDomain S := by
  let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have hf_homeo : IsHomeomorph f.base := IsUniversalHomeomorphism.isHomeomorph f
  let P₀ : Spec (.of R) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)
  obtain ⟨Q₀, hQ₀⟩ := hf_homeo.surjective P₀
  have hQ₀_le : ∀ Q : Spec (.of S), Q₀.asIdeal ≤ Q.asIdeal := by
    intro Q
    have hspecR : f.base Q₀ ⤳ f.base Q := by
      rw [hQ₀]
      exact (PrimeSpectrum.le_iff_specializes (P₀ : PrimeSpectrum R) (f.base Q)).mp bot_le
    have hspecS : Q₀ ⤳ Q := hf_homeo.isInducing.specializes_iff.mp hspecR
    exact (PrimeSpectrum.le_iff_specializes (Q₀ : PrimeSpectrum S) Q).mpr hspecS
  have hQ₀_bot : Q₀.asIdeal = ⊥ := by
    apply le_antisymm _ bot_le
    intro s hs
    have hnil : s ∈ _root_.nilradical S := by
      rw [_root_.nilradical_eq_sInf S]
      simp only [Ideal.mem_sInf, Set.mem_ofPred_eq]
      intro P hP
      exact hQ₀_le (⟨P, hP⟩ : PrimeSpectrum S) hs
    exact Ideal.mem_bot.mpr (_root_.IsReduced.eq_zero s hnil)
  have _ : (⊥ : Ideal S).IsPrime := hQ₀_bot ▸ Q₀.isPrime
  exact IsDomain.of_bot_isPrime S

/-- Compatibility of `baseChangeLocalizationAwayAlgEquiv` with the canonical localization map
`R₀ ⊗[R₁] A₁ → R₀ ⊗[R₁] Localization.Away g₁`. -/
lemma baseChange_localizationAway_refl_comp {R₁ R₀ A₁ : Type u} [CommRing R₁]
    [CommRing R₀] [CommRing A₁] [Algebra R₁ R₀] [Algebra R₁ A₁] (g₁ : A₁) :
    let e := baseChangeLocalizationAwayAlgEquiv
      (AlgEquiv.refl : (R₀ ⊗[R₁] A₁) ≃ₐ[R₀] (R₀ ⊗[R₁] A₁)) g₁
    let m : (R₀ ⊗[R₁] A₁) →ₐ[R₀] (R₀ ⊗[R₁] Localization.Away g₁) :=
      Algebra.TensorProduct.map (AlgHom.id R₀ R₀)
        (IsScalarTower.toAlgHom R₁ A₁ (Localization.Away g₁))
    ∀ x : R₀ ⊗[R₁] A₁,
      e (m x) = algebraMap (R₀ ⊗[R₁] A₁) (Localization.Away ((1 : R₀) ⊗ₜ[R₁] g₁)) x := by
  intro e m x
  refine TensorProduct.inductionOn x (fun r₀ a₁ ↦ ?_) (fun u v hu hv ↦ by
    rw [map_add, map_add, map_add, hu, hv]; rfl)
  have h1 : m (r₀ ⊗ₜ[R₁] a₁) = r₀ ⊗ₜ[R₁] algebraMap A₁ (Localization.Away g₁) a₁ := rfl
  rw [h1]
  exact baseChangeLocalizationAwayAlgEquiv_apply_tmul
    (AlgEquiv.refl : (R₀ ⊗[R₁] A₁) ≃ₐ[R₀] (R₀ ⊗[R₁] A₁)) g₁ a₁ r₀

/-- Range of `Spec (R₀ ⊗[R₁] Localization.Away g₁) ⟶ Spec (R₀ ⊗[R₁] A₁)` is `D(1 ⊗ g₁)`. -/
lemma range_Spec_map_baseChange_localizationAway {R₁ R₀ A₁ : Type u} [CommRing R₁]
    [CommRing R₀] [CommRing A₁] [Algebra R₁ R₀] [Algebra R₁ A₁] (g₁ : A₁) :
    Set.range (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id R₀ R₀)
        (IsScalarTower.toAlgHom R₁ A₁ (Localization.Away g₁))).toRingHom)).base =
      (PrimeSpectrum.basicOpen ((1 : R₀) ⊗ₜ[R₁] g₁) : Set (PrimeSpectrum (R₀ ⊗[R₁] A₁))) := by
  let e := baseChangeLocalizationAwayAlgEquiv
    (AlgEquiv.refl : (R₀ ⊗[R₁] A₁) ≃ₐ[R₀] (R₀ ⊗[R₁] A₁)) g₁
  let j := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.map (AlgHom.id R₀ R₀)
      (IsScalarTower.toAlgHom R₁ A₁ (Localization.Away g₁))).toRingHom)
  let eSpec : Spec (.of (Localization.Away ((1 : R₀) ⊗ₜ[R₁] g₁))) ⟶
      Spec (.of (R₀ ⊗[R₁] Localization.Away g₁)) :=
    Spec.map (CommRingCat.ofHom e.toRingHom)
  have hcomp : eSpec ≫ j =
      Spec.map (CommRingCat.ofHom
        (algebraMap (R₀ ⊗[R₁] A₁) (Localization.Away ((1 : R₀) ⊗ₜ[R₁] g₁)))) := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact baseChange_localizationAway_refl_comp g₁ x
  have he_surj : Function.Surjective eSpec.base := by
    have _ : IsIso (CommRingCat.ofHom e.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom e.toRingHom)).mpr e.bijective
    have _ : IsIso eSpec :=
      Functor.map_isIso Scheme.Spec (CommRingCat.ofHom e.toRingHom).op
    exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso eSpec))).surjective
  rw [← PrimeSpectrum.localization_away_comap_range
      (Localization.Away ((1 : R₀) ⊗ₜ[R₁] g₁)) ((1 : R₀) ⊗ₜ[R₁] g₁)]
  change Set.range j.base =
    Set.range (Spec.map (CommRingCat.ofHom
      (algebraMap (R₀ ⊗[R₁] A₁) (Localization.Away ((1 : R₀) ⊗ₜ[R₁] g₁))))).base
  rw [← hcomp, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, he_surj.range_eq,
    Set.image_univ]

/-- Canonical morphism `Spec (R₀ ⊗[R₁] B₁) ⟶ pullback π₁ i₁₀` induced by an `R₁`-morphism
`k₁ : Spec B₁ ⟶ V₁`. -/
noncomputable def pbLiftTensor {R₁ R₀ B₁ : Type u} [CommRing R₁] [CommRing R₀]
    [CommRing B₁] [Algebra R₁ R₀] [Algebra R₁ B₁] {V₁ : Scheme.{u}}
    (π₁ : V₁ ⟶ Spec (.of R₁)) (k₁ : Spec (.of B₁) ⟶ V₁)
    (hk₁ : k₁ ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁))) :
    Spec (.of (R₀ ⊗[R₁] B₁)) ⟶
      pullback π₁ (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))) :=
  pullback.lift
    (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := R₁) (A := R₀) (B := B₁)).toRingHom) ≫ k₁)
    (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁) (A := R₀) (B := B₁)).toRingHom))
    (by
      rw [Category.assoc, hk₁, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      ext r₁
      change (1 : R₀) ⊗ₜ[R₁] algebraMap R₁ B₁ r₁ = algebraMap R₁ R₀ r₁ ⊗ₜ[R₁] (1 : B₁)
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.algebraMap_eq_smul_one])

/-- First projection of `pbLiftTensor`. -/
lemma pbLiftTensor_fst {R₁ R₀ B₁ : Type u} [CommRing R₁] [CommRing R₀]
    [CommRing B₁] [Algebra R₁ R₀] [Algebra R₁ B₁] {V₁ : Scheme.{u}}
    (π₁ : V₁ ⟶ Spec (.of R₁)) (k₁ : Spec (.of B₁) ⟶ V₁)
    (hk₁ : k₁ ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁))) :
    pbLiftTensor (R₀ := R₀) π₁ k₁ hk₁ ≫
        pullback.fst π₁ (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R₁) (A := R₀) (B := B₁)).toRingHom) ≫ k₁ :=
  pullback.lift_fst _ _ _

/-- Second projection of `pbLiftTensor`. -/
lemma pbLiftTensor_snd {R₁ R₀ B₁ : Type u} [CommRing R₁] [CommRing R₀]
    [CommRing B₁] [Algebra R₁ R₀] [Algebra R₁ B₁] {V₁ : Scheme.{u}}
    (π₁ : V₁ ⟶ Spec (.of R₁)) (k₁ : Spec (.of B₁) ⟶ V₁)
    (hk₁ : k₁ ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁))) :
    pbLiftTensor (R₀ := R₀) π₁ k₁ hk₁ ≫
        pullback.snd π₁ (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁) (A := R₀) (B := B₁)).toRingHom) :=
  pullback.lift_snd _ _ _

/-- Functoriality of `pbLiftTensor` under precomposition with an `R₁`-algebra map `A₁ → B₁`. -/
lemma pbLiftTensor_comp_loc {R₁ R₀ A₁ B₁ : Type u} [CommRing R₁] [CommRing R₀]
    [CommRing A₁] [CommRing B₁] [Algebra R₁ R₀] [Algebra R₁ A₁] [Algebra R₁ B₁]
    [Algebra A₁ B₁] [IsScalarTower R₁ A₁ B₁] {V₁ : Scheme.{u}}
    (π₁ : V₁ ⟶ Spec (.of R₁)) (m₁ : Spec (.of A₁) ⟶ V₁)
    (hm₁ : m₁ ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap R₁ A₁)))
    (hk₁ : (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)) ≫ m₁) ≫ π₁ =
      Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁))) :
    pbLiftTensor (R₀ := R₀) π₁ (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)) ≫ m₁) hk₁ =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id R₀ R₀)
          (IsScalarTower.toAlgHom R₁ A₁ B₁)).toRingHom) ≫
        pbLiftTensor (R₀ := R₀) π₁ m₁ hm₁ := by
  apply pullback.hom_ext
  · rw [pbLiftTensor_fst, Category.assoc, pbLiftTensor_fst,
      ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg (· ≫ m₁) (congrArg Scheme.Spec.map (congrArg Quiver.Hom.op ?_))
    apply CommRingCat.hom_ext; ext a₁; simp
  · rw [pbLiftTensor_snd, Category.assoc, pbLiftTensor_snd, ← Spec.map_comp]
    refine congrArg Scheme.Spec.map (congrArg Quiver.Hom.op ?_)
    apply CommRingCat.hom_ext; ext r₀; simp

private noncomputable def pbLiftTensorPullbackIso {R₁ R₀ B₁ : Type u} [CommRing R₁] [CommRing R₀]
    [CommRing B₁] [Algebra R₁ R₀] [Algebra R₁ B₁] :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁)))
      (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))) ≅ Spec (.of (R₀ ⊗[R₁] B₁)) :=
  pullbackSpecIso R₁ B₁ R₀ ≪≫ Scheme.Spec.mapIso
    ((Algebra.TensorProduct.comm R₁ B₁ R₀).toRingEquiv.toCommRingCatIso.symm).op

private lemma pbLiftTensorPullbackIso_hom_comp {R₁ R₀ B₁ : Type u} [CommRing R₁] [CommRing R₀]
    [CommRing B₁] [Algebra R₁ R₀] [Algebra R₁ B₁] {V₁ : Scheme.{u}}
    (π₁ : V₁ ⟶ Spec (.of R₁)) (k₁ : Spec (.of B₁) ⟶ V₁)
    (hk₁ : k₁ ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁))) :
    (pbLiftTensorPullbackIso (R₁ := R₁) (R₀ := R₀) (B₁ := B₁)).hom ≫
        pbLiftTensor (R₀ := R₀) π₁ k₁ hk₁ =
      pullback.map (Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁)))
        (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))) π₁
        (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))) k₁ (𝟙 _) (𝟙 _)
        (by simpa using hk₁.symm) (by simp) := by
  let eC : CommRingCat.of (R₀ ⊗[R₁] B₁) ≅ CommRingCat.of (B₁ ⊗[R₁] R₀) :=
    (Algebra.TensorProduct.comm R₁ B₁ R₀).toRingEquiv.toCommRingCatIso.symm
  apply pullback.hom_ext
  · rw [Category.assoc, pbLiftTensor, pullback.lift_fst, pullback.lift_fst]
    dsimp only [pbLiftTensorPullbackIso, Iso.trans_hom, Functor.mapIso_hom]
    rw [Category.assoc, ← Category.assoc (Scheme.Spec.map eC.op.hom)]
    change (pullbackSpecIso R₁ B₁ R₀).hom ≫
        ((Spec.map eC.hom ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := R₁) (A := R₀) (B := B₁)).toRingHom)) ≫ k₁) =
      pullback.fst _ _ ≫ k₁
    rw [← Spec.map_comp]
    have hinc : CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := R₁) (A := R₀) (B := B₁)).toRingHom ≫ eC.hom =
        CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom (R := R₁) (A := B₁) (B := R₀)) := by
      apply CommRingCat.hom_ext; ext b₁; rfl
    rw [hinc, ← Category.assoc, pullbackSpecIso_hom_fst]
  · rw [Category.assoc, pbLiftTensor, pullback.lift_snd, pullback.lift_snd, Category.comp_id]
    dsimp only [pbLiftTensorPullbackIso, Iso.trans_hom, Functor.mapIso_hom]
    rw [Category.assoc]
    change (pullbackSpecIso R₁ B₁ R₀).hom ≫
        (Spec.map eC.hom ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁)
            (A := R₀) (B := B₁)).toRingHom)) =
      pullback.snd _ _
    rw [← Spec.map_comp]
    have hinc : CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁)
            (A := R₀) (B := B₁)).toRingHom ≫ eC.hom =
        CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := R₁) (A := B₁) (B := R₀)).toRingHom := by
      apply CommRingCat.hom_ext; ext r₀; rfl
    rw [hinc]
    exact pullbackSpecIso_hom_snd R₁ B₁ R₀

/-- `pbLiftTensor` is an open immersion whenever `k₁` is an open immersion. -/
lemma isOpenImmersion_pbLiftTensor {R₁ R₀ B₁ : Type u} [CommRing R₁] [CommRing R₀]
    [CommRing B₁] [Algebra R₁ R₀] [Algebra R₁ B₁] {V₁ : Scheme.{u}}
    (π₁ : V₁ ⟶ Spec (.of R₁)) (k₁ : Spec (.of B₁) ⟶ V₁) [IsOpenImmersion k₁]
    (hk₁ : k₁ ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁))) :
    IsOpenImmersion (pbLiftTensor (R₀ := R₀) π₁ k₁ hk₁) := by
  let i₁₀ : Spec (.of R₀) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))
  let pB₁ : Spec (.of B₁) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁))
  let ePB := pbLiftTensorPullbackIso (R₁ := R₁) (R₀ := R₀) (B₁ := B₁)
  let m := pullback.map pB₁ i₁₀ π₁ i₁₀ k₁ (𝟙 _) (𝟙 _) (by simpa [pB₁] using hk₁.symm) (by simp)
  have hm_open : IsOpenImmersion m := by
    have hpb : IsPullback (pullback.fst pB₁ i₁₀) m k₁ (pullback.fst π₁ i₁₀) :=
      IsPullback.of_bot (by rw [hk₁]; simpa [m] using IsPullback.of_hasPullback pB₁ i₁₀)
        (by simp [m]) (IsPullback.of_hasPullback π₁ i₁₀)
    exact MorphismProperty.of_isPullback hpb inferInstance
  have hfac : pbLiftTensor (R₀ := R₀) π₁ k₁ hk₁ = ePB.inv ≫ m := by
    rw [Iso.eq_inv_comp]
    exact pbLiftTensorPullbackIso_hom_comp π₁ k₁ hk₁
  rw [hfac]
  exact inferInstance

/-- Range of `pbLiftTensor` is the preimage of `Set.range k₁.base` along `pullback.fst`. -/
lemma range_pbLiftTensor {R₁ R₀ B₁ : Type u} [CommRing R₁] [CommRing R₀]
    [CommRing B₁] [Algebra R₁ R₀] [Algebra R₁ B₁] {V₁ : Scheme.{u}}
    (π₁ : V₁ ⟶ Spec (.of R₁)) (k₁ : Spec (.of B₁) ⟶ V₁) [IsOpenImmersion k₁]
    (hk₁ : k₁ ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁))) :
    Set.range (pbLiftTensor (R₀ := R₀) π₁ k₁ hk₁).base =
      (pullback.fst π₁ (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀)))).base ⁻¹'
        Set.range k₁.base := by
  let i₁₀ : Spec (.of R₀) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))
  let pB₁ : Spec (.of B₁) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁))
  let ePB := pbLiftTensorPullbackIso (R₁ := R₁) (R₀ := R₀) (B₁ := B₁)
  let m := pullback.map pB₁ i₁₀ π₁ i₁₀ k₁ (𝟙 _) (𝟙 _) (by simpa [pB₁] using hk₁.symm) (by simp)
  have hfac : ePB.hom ≫ pbLiftTensor (R₀ := R₀) π₁ k₁ hk₁ = m :=
    pbLiftTensorPullbackIso_hom_comp π₁ k₁ hk₁
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R₁) (A := R₀) (B := B₁)).toRingHom) x, ?_⟩
    change (Spec.map _ ≫ k₁) x = (pbLiftTensor (R₀ := R₀) π₁ k₁ hk₁ ≫ pullback.fst π₁ i₁₀) x
    rw [pbLiftTensor, pullback.lift_fst]
  · intro hy
    have hyU : y ∈ (pullback.fst π₁ i₁₀) ⁻¹ᵁ k₁.opensRange := hy
    let U : (pullback π₁ i₁₀).Opens := (pullback.fst π₁ i₁₀) ⁻¹ᵁ k₁.opensRange
    let liftK : U.toScheme ⟶ Spec (.of B₁) :=
      ((pullback.fst π₁ i₁₀).resLE k₁.opensRange U le_rfl) ≫ k₁.isoOpensRange.inv
    have hliftK : liftK ≫ k₁ = U.ι ≫ pullback.fst π₁ i₁₀ := by
      dsimp only [liftK]
      rw [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp, Scheme.Hom.resLE_comp_ι]
    let jU : U.toScheme ⟶ pullback pB₁ i₁₀ :=
      pullback.lift liftK (U.ι ≫ pullback.snd π₁ i₁₀) (by
        dsimp only [pB₁]
        rw [← hk₁, ← Category.assoc, hliftK, Category.assoc, pullback.condition, Category.assoc])
    refine ⟨ePB.hom (jU ⟨y, hyU⟩), ?_⟩
    have hjU_m : jU ≫ m = U.ι := by
      apply pullback.hom_ext
      · simp [jU, m, hliftK]
      · simp [jU, m]
    change (jU ≫ ePB.hom ≫ pbLiftTensor (R₀ := R₀) π₁ k₁ hk₁) ⟨y, hyU⟩ = y
    rw [hfac, hjU_m]
    rfl

end QuotientAndDomainHelpers

/-! ### 2. Ferrand's Common-Affine-Open Shrinking Lemma (Lemme 5.2) -/

section FerrandShrinking

private lemma ferrand_pick_affine_chart
    {R R₀ : Type u} [CommRing R] [CommRing R₀] [Algebra R R₀]
    (V : (Spec (.of R)).Etale)
    (v₀ : (pullback V.hom (Spec.map (CommRingCat.ofHom (algebraMap R R₀))) : Scheme.{u})) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A)
      (m : Spec (.of A) ⟶ V.left) (_ : IsOpenImmersion m)
      (hm : m ≫ V.hom = Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (z : Spec (.of (R₀ ⊗[R] A))),
      pbLiftTensor (R₀ := R₀) V.hom m hm z = v₀ := by
  let i₀ : Spec (.of R₀) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R₀))
  let v : V.left := pullback.fst V.hom i₀ v₀
  obtain ⟨W, hW, hv, -⟩ := exists_isAffineOpen_mem_and_subset (x := v) (U := ⊤) trivial
  let A : Type u := Γ(V.left, W)
  let m : Spec (.of A) ⟶ V.left := hW.isoSpec.inv ≫ W.ι
  have hm_open : IsOpenImmersion m := inferInstance
  obtain ⟨fA, hfA⟩ := Spec.map_surjective (m ≫ V.hom)
  let _ : Algebra R A := fA.hom.toAlgebra
  have hA_et : Algebra.Etale R A := by
    have : Etale (Spec.map fA) := hfA ▸ (inferInstance : Etale (m ≫ V.hom))
    exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp this)
  have hm_w : m ≫ V.hom = Spec.map (CommRingCat.ofHom (algebraMap R A)) := hfA.symm
  have hv₀_t : v₀ ∈ Set.range (pbLiftTensor (R₀ := R₀) V.hom m hm_w).base := by
    rw [range_pbLiftTensor]
    refine ⟨hW.isoSpec.hom ⟨v, hv⟩, ?_⟩
    change W.ι ((hW.isoSpec.hom ≫ hW.isoSpec.inv) ⟨v, hv⟩) = v
    rw [Iso.hom_inv_id]; rfl
  obtain ⟨z, hz⟩ := hv₀_t
  exact ⟨A, inferInstance, inferInstance, hA_et, m, hm_open, hm_w, z, hz⟩

private lemma ferrand_shrink_first_chart
    {R₁ R₂ R₀ A₁ A₂ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₀]
    [CommRing A₁] [CommRing A₂]
    [Algebra R₁ R₀] [Algebra R₂ R₀] [Algebra R₁ A₁] [Algebra R₂ A₂]
    [Algebra.Etale R₁ A₁]
    (hp₁₀ : Function.Surjective (algebraMap R₁ R₀))
    (V₁ : (Spec (.of R₁)).Etale) (V₂ : (Spec (.of R₂)).Etale)
    (αL : pullback V₁.hom (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))) ≅
      pullback V₂.hom (Spec.map (CommRingCat.ofHom (algebraMap R₂ R₀))))
    (hαL_snd : αL.hom ≫ pullback.snd V₂.hom (Spec.map (CommRingCat.ofHom (algebraMap R₂ R₀))) =
      pullback.snd V₁.hom (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))))
    (m₁ : Spec (.of A₁) ⟶ V₁.left) [IsOpenImmersion m₁]
    (hm₁_w : m₁ ≫ V₁.hom = Spec.map (CommRingCat.ofHom (algebraMap R₁ A₁)))
    (m₂ : Spec (.of A₂) ⟶ V₂.left) [IsOpenImmersion m₂]
    (hm₂_w : m₂ ≫ V₂.hom = Spec.map (CommRingCat.ofHom (algebraMap R₂ A₂)))
    (z₁ : Spec (.of (R₀ ⊗[R₁] A₁))) (z₂ : Spec (.of (R₀ ⊗[R₂] A₂)))
    (hz₁₂ : αL.hom (pbLiftTensor (R₀ := R₀) V₁.hom m₁ hm₁_w z₁) =
      pbLiftTensor (R₀ := R₀) V₂.hom m₂ hm₂_w z₂) :
    ∃ (A₁' : Type u) (_ : CommRing A₁') (_ : Algebra R₁ A₁') (_ : Algebra.Etale R₁ A₁')
      (m₁' : Spec (.of A₁') ⟶ V₁.left) (_ : IsOpenImmersion m₁')
      (hm₁'_w : m₁' ≫ V₁.hom = Spec.map (CommRingCat.ofHom (algebraMap R₁ A₁')))
      (u : Spec (.of (R₀ ⊗[R₁] A₁')) ⟶ Spec (.of (R₀ ⊗[R₂] A₂)))
      (_ : IsOpenImmersion u)
      (ψu_cat : CommRingCat.of (R₀ ⊗[R₂] A₂) ⟶ CommRingCat.of (R₀ ⊗[R₁] A₁'))
      (z₁' : Spec (.of (R₀ ⊗[R₁] A₁'))),
      Spec.map ψu_cat = u ∧
      (∀ r₀ : R₀, ψu_cat.hom (r₀ ⊗ₜ[R₂] (1 : A₂)) = r₀ ⊗ₜ[R₁] (1 : A₁')) ∧
      u ≫ pbLiftTensor (R₀ := R₀) V₂.hom m₂ hm₂_w =
        pbLiftTensor (R₀ := R₀) V₁.hom m₁' hm₁'_w ≫ αL.hom ∧
      u z₁' = z₂ ∧
      pbLiftTensor (R₀ := R₀) V₁.hom m₁' hm₁'_w z₁' =
        pbLiftTensor (R₀ := R₀) V₁.hom m₁ hm₁_w z₁ := by
  let i₁₀ : Spec (.of R₀) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))
  let i₂₀ : Spec (.of R₀) ⟶ Spec (.of R₂) := Spec.map (CommRingCat.ofHom (algebraMap R₂ R₀))
  let t₁ : Spec (.of (R₀ ⊗[R₁] A₁)) ⟶ pullback V₁.hom i₁₀ := pbLiftTensor (R₀ := R₀) V₁.hom m₁ hm₁_w
  let t₂ : Spec (.of (R₀ ⊗[R₂] A₂)) ⟶ pullback V₂.hom i₂₀ := pbLiftTensor (R₀ := R₀) V₂.hom m₂ hm₂_w
  have _ : IsOpenImmersion t₁ := isOpenImmersion_pbLiftTensor V₁.hom m₁ hm₁_w
  have _ : IsOpenImmersion t₂ := isOpenImmersion_pbLiftTensor V₂.hom m₂ hm₂_w
  have hz₁_mem : z₁ ∈ (t₁ ≫ αL.hom) ⁻¹ᵁ t₂.opensRange := by
    change αL.hom (t₁ z₁) ∈ Set.range t₂.base
    rw [hz₁₂]; exact ⟨z₂, rfl⟩
  obtain ⟨_, ⟨g₁₀, rfl⟩, hg₁₀_mem, hg₁₀_sub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R₀ ⊗[R₁] A₁)).mem_nhds_iff.mp
      (((t₁ ≫ αL.hom) ⁻¹ᵁ t₂.opensRange).isOpen.mem_nhds hz₁_mem)
  obtain ⟨g₁, hg₁⟩ := includeRight_surjective_of_surjective (A₁ := A₁) hp₁₀ g₁₀
  let A₁' := Localization.Away g₁
  have hA₁'_et : Algebra.Etale R₁ A₁' := inferInstance
  let loc₁ : Spec (.of A₁') ⟶ Spec (.of A₁) :=
    Spec.map (CommRingCat.ofHom (algebraMap A₁ A₁'))
  have _ : IsOpenImmersion loc₁ :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of A₁) g₁
  let m₁' : Spec (.of A₁') ⟶ V₁.left := loc₁ ≫ m₁
  have hm₁'_open : IsOpenImmersion m₁' := inferInstance
  have hm₁'_w : m₁' ≫ V₁.hom = Spec.map (CommRingCat.ofHom (algebraMap R₁ A₁')) := by
    dsimp only [m₁', loc₁]
    rw [Category.assoc, hm₁_w, ← Spec.map_comp]
    rfl
  let t₁' : Spec (.of (R₀ ⊗[R₁] A₁')) ⟶ pullback V₁.hom i₁₀ :=
    pbLiftTensor (R₀ := R₀) V₁.hom m₁' hm₁'_w
  have _ : IsOpenImmersion t₁' := isOpenImmersion_pbLiftTensor V₁.hom m₁' hm₁'_w
  let jA₁' : Spec (.of (R₀ ⊗[R₁] A₁')) ⟶ Spec (.of (R₀ ⊗[R₁] A₁)) :=
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id R₀ R₀)
        (IsScalarTower.toAlgHom R₁ A₁ A₁')).toRingHom)
  have ht₁'_fac : t₁' = jA₁' ≫ t₁ :=
    pbLiftTensor_comp_loc (R₀ := R₀) V₁.hom m₁ hm₁_w hm₁'_w
  have hjA₁'_range :
      Set.range jA₁'.base = (PrimeSpectrum.basicOpen g₁₀ : Set (PrimeSpectrum (R₀ ⊗[R₁] A₁))) := by
    rw [← hg₁]
    exact range_Spec_map_baseChange_localizationAway g₁
  have hz₁_in_jA₁' : z₁ ∈ Set.range jA₁'.base := by
    rw [hjA₁'_range]; exact hg₁₀_mem
  obtain ⟨z₁', hz₁'⟩ := hz₁_in_jA₁'
  have ht₁'_range : Set.range (t₁' ≫ αL.hom).base ⊆ Set.range t₂.base := by
    rintro _ ⟨x, rfl⟩
    have hx : jA₁' x ∈ (PrimeSpectrum.basicOpen g₁₀ : Set (PrimeSpectrum (R₀ ⊗[R₁] A₁))) := by
      rw [← hjA₁'_range]; exact ⟨x, rfl⟩
    have hmem : jA₁' x ∈ (t₁ ≫ αL.hom) ⁻¹ᵁ t₂.opensRange := hg₁₀_sub hx
    rw [ht₁'_fac]
    exact hmem
  let u : Spec (.of (R₀ ⊗[R₁] A₁')) ⟶ Spec (.of (R₀ ⊗[R₂] A₂)) :=
    IsOpenImmersion.lift t₂ (t₁' ≫ αL.hom) ht₁'_range
  have hu_comp : u ≫ t₂ = t₁' ≫ αL.hom := IsOpenImmersion.lift_fac _ _ _
  have hu_open : IsOpenImmersion u := by
    have _ : Etale (u ≫ t₂) := by rw [hu_comp]; infer_instance
    have _ : Etale u := Etale.of_comp u t₂
    have _ : UniversallyInjective (u ≫ t₂) := by rw [hu_comp]; infer_instance
    have _ : UniversallyInjective u := universallyInjective_of_comp u t₂
    exact IsOpenImmersion.of_etale_of_universallyInjective u
  obtain ⟨ψu_cat, hψu⟩ := Spec.map_surjective u
  have hψu_R₀ : ∀ r₀ : R₀, ψu_cat.hom (r₀ ⊗ₜ[R₂] (1 : A₂)) = r₀ ⊗ₜ[R₁] (1 : A₁') := by
    have hspec : u ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft (R := R₂) (S := R₂) (A := R₀) (B := A₂)).toRingHom) =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁)
            (A := R₀) (B := A₁')).toRingHom) := by
      rw [← pbLiftTensor_snd (R₀ := R₀) V₂.hom m₂ hm₂_w,
        ← pbLiftTensor_snd (R₀ := R₀) V₁.hom m₁' hm₁'_w,
        ← Category.assoc, hu_comp, Category.assoc, hαL_snd]
    rw [← hψu, ← Spec.map_comp] at hspec
    have hhom := Quiver.Hom.op_inj (Scheme.Spec.map_injective hspec)
    exact fun r₀ ↦ ConcreteCategory.congr_hom hhom r₀
  have huz₁' : u z₁' = z₂ := by
    apply t₂.isOpenEmbedding.injective
    have h1 : t₂ (u z₁') = (u ≫ t₂) z₁' := rfl
    rw [h1, hu_comp]
    change αL.hom (t₁' z₁') = t₂ z₂
    rw [ht₁'_fac]
    change αL.hom (t₁ (jA₁' z₁')) = t₂ z₂
    rw [hz₁', hz₁₂]
  have ht₁'_z₁' : t₁' z₁' = t₁ z₁ := by
    rw [ht₁'_fac]
    change t₁ (jA₁' z₁') = t₁ z₁
    rw [hz₁']
  exact ⟨A₁', inferInstance, inferInstance, hA₁'_et, m₁', hm₁'_open, hm₁'_w,
    u, hu_open, ψu_cat, z₁', hψu, hψu_R₀, hu_comp, huz₁', ht₁'_z₁'⟩

private lemma ferrand_shrink_second_chart
    {R₁ R₂ R₀ A₁' A₂ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₀]
    [CommRing A₁'] [CommRing A₂]
    [Algebra R₁ R₀] [Algebra R₂ R₀] [Algebra R₁ A₁'] [Algebra R₂ A₂]
    [Algebra.Etale R₁ A₁'] [Algebra.Etale R₂ A₂]
    (hp₁₀ : Function.Surjective (algebraMap R₁ R₀))
    (hp₂₀ : Function.Surjective (algebraMap R₂ R₀))
    (V₁ : (Spec (.of R₁)).Etale) (V₂ : (Spec (.of R₂)).Etale)
    (αL : pullback V₁.hom (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))) ≅
      pullback V₂.hom (Spec.map (CommRingCat.ofHom (algebraMap R₂ R₀))))
    (m₁' : Spec (.of A₁') ⟶ V₁.left) [IsOpenImmersion m₁']
    (hm₁'_w : m₁' ≫ V₁.hom = Spec.map (CommRingCat.ofHom (algebraMap R₁ A₁')))
    (m₂ : Spec (.of A₂) ⟶ V₂.left) [IsOpenImmersion m₂]
    (hm₂_w : m₂ ≫ V₂.hom = Spec.map (CommRingCat.ofHom (algebraMap R₂ A₂)))
    (u : Spec (.of (R₀ ⊗[R₁] A₁')) ⟶ Spec (.of (R₀ ⊗[R₂] A₂))) [IsOpenImmersion u]
    (ψu_cat : CommRingCat.of (R₀ ⊗[R₂] A₂) ⟶ CommRingCat.of (R₀ ⊗[R₁] A₁'))
    (hψu : Spec.map ψu_cat = u)
    (hψu_R₀ : ∀ r₀ : R₀, ψu_cat.hom (r₀ ⊗ₜ[R₂] (1 : A₂)) = r₀ ⊗ₜ[R₁] (1 : A₁'))
    (hu_comp : u ≫ pbLiftTensor (R₀ := R₀) V₂.hom m₂ hm₂_w =
      pbLiftTensor (R₀ := R₀) V₁.hom m₁' hm₁'_w ≫ αL.hom)
    (z₁' : Spec (.of (R₀ ⊗[R₁] A₁'))) (z₂ : Spec (.of (R₀ ⊗[R₂] A₂)))
    (huz₁' : u z₁' = z₂) :
    ∃ (B₁ : Type u) (_ : CommRing B₁) (_ : Algebra R₁ B₁) (_ : Algebra.Etale R₁ B₁)
      (B₂ : Type u) (_ : CommRing B₂) (_ : Algebra R₂ B₂) (_ : Algebra.Etale R₂ B₂)
      (k₁ : Spec (.of B₁) ⟶ V₁.left) (_ : IsOpenImmersion k₁)
      (hk₁ : k₁ ≫ V₁.hom = Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁)))
      (k₂ : Spec (.of B₂) ⟶ V₂.left) (_ : IsOpenImmersion k₂)
      (hk₂ : k₂ ≫ V₂.hom = Spec.map (CommRingCat.ofHom (algebraMap R₂ B₂)))
      (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂)),
      pbLiftTensor (R₀ := R₀) V₁.hom m₁' hm₁'_w z₁' ∈
        Set.range (pbLiftTensor (R₀ := R₀) V₁.hom k₁ hk₁).base ∧
      pbLiftTensor (R₀ := R₀) V₁.hom k₁ hk₁ ≫ αL.hom =
        Spec.map (CommRingCat.ofHom θ.symm.toRingHom) ≫
          pbLiftTensor (R₀ := R₀) V₂.hom k₂ hk₂ := by
  let _ : Algebra (R₀ ⊗[R₂] A₂) (R₀ ⊗[R₁] A₁') := ψu_cat.hom.toAlgebra
  have _ : IsScalarTower R₀ (R₀ ⊗[R₂] A₂) (R₀ ⊗[R₁] A₁') :=
    IsScalarTower.of_algebraMap_eq fun r₀ ↦ (hψu_R₀ r₀).symm
  let i₁₀ : Spec (.of R₀) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))
  let i₂₀ : Spec (.of R₀) ⟶ Spec (.of R₂) := Spec.map (CommRingCat.ofHom (algebraMap R₂ R₀))
  let t₁' : Spec (.of (R₀ ⊗[R₁] A₁')) ⟶ pullback V₁.hom i₁₀ :=
    pbLiftTensor (R₀ := R₀) V₁.hom m₁' hm₁'_w
  let t₂ : Spec (.of (R₀ ⊗[R₂] A₂)) ⟶ pullback V₂.hom i₂₀ :=
    pbLiftTensor (R₀ := R₀) V₂.hom m₂ hm₂_w
  have hz₂_u : z₂ ∈ u.opensRange := ⟨z₁', huz₁'⟩
  obtain ⟨_, ⟨g₂₀, rfl⟩, hg₂₀_mem, hg₂₀_sub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R₀ ⊗[R₂] A₂)).mem_nhds_iff.mp
      (u.opensRange.isOpen.mem_nhds hz₂_u)
  obtain ⟨g₂, hg₂⟩ := includeRight_surjective_of_surjective (A₁ := A₂) hp₂₀ g₂₀
  let B₂ := Localization.Away g₂
  have hB₂_et : Algebra.Etale R₂ B₂ := inferInstance
  let loc₂ : Spec (.of B₂) ⟶ Spec (.of A₂) :=
    Spec.map (CommRingCat.ofHom (algebraMap A₂ B₂))
  have _ : IsOpenImmersion loc₂ :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of A₂) g₂
  let k₂ : Spec (.of B₂) ⟶ V₂.left := loc₂ ≫ m₂
  have hk₂_open : IsOpenImmersion k₂ := inferInstance
  have hk₂_w : k₂ ≫ V₂.hom = Spec.map (CommRingCat.ofHom (algebraMap R₂ B₂)) := by
    dsimp only [k₂, loc₂]
    rw [Category.assoc, hm₂_w, ← Spec.map_comp]
    rfl
  let jB₂ : Spec (.of (R₀ ⊗[R₂] B₂)) ⟶ Spec (.of (R₀ ⊗[R₂] A₂)) :=
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id R₀ R₀)
        (IsScalarTower.toAlgHom R₂ A₂ B₂)).toRingHom)
  have ht₂'_fac : pbLiftTensor (R₀ := R₀) V₂.hom k₂ hk₂_w = jB₂ ≫ t₂ :=
    pbLiftTensor_comp_loc (R₀ := R₀) V₂.hom m₂ hm₂_w hk₂_w
  let g₁'₀ : R₀ ⊗[R₁] A₁' := ψu_cat.hom g₂₀
  obtain ⟨g₁', hg₁'⟩ := includeRight_surjective_of_surjective (A₁ := A₁') hp₁₀ g₁'₀
  let B₁ := Localization.Away g₁'
  have hB₁_et : Algebra.Etale R₁ B₁ := inferInstance
  let loc₁' : Spec (.of B₁) ⟶ Spec (.of A₁') :=
    Spec.map (CommRingCat.ofHom (algebraMap A₁' B₁))
  have _ : IsOpenImmersion loc₁' :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of A₁') g₁'
  let k₁ : Spec (.of B₁) ⟶ V₁.left := loc₁' ≫ m₁'
  have hk₁_open : IsOpenImmersion k₁ := inferInstance
  have hk₁_w : k₁ ≫ V₁.hom = Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁)) := by
    dsimp only [k₁, loc₁']
    rw [Category.assoc, hm₁'_w, ← Spec.map_comp]
    rfl
  let jB₁ : Spec (.of (R₀ ⊗[R₁] B₁)) ⟶ Spec (.of (R₀ ⊗[R₁] A₁')) :=
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id R₀ R₀)
        (IsScalarTower.toAlgHom R₁ A₁' B₁)).toRingHom)
  have ht₁''_fac : pbLiftTensor (R₀ := R₀) V₁.hom k₁ hk₁_w = jB₁ ≫ t₁' :=
    pbLiftTensor_comp_loc (R₀ := R₀) V₁.hom m₁' hm₁'_w hk₁_w
  have hspec_open :
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (R₀ ⊗[R₂] A₂) (R₀ ⊗[R₁] A₁')))) := by
    have : Spec.map (CommRingCat.ofHom (algebraMap (R₀ ⊗[R₂] A₂) (R₀ ⊗[R₁] A₁'))) = u := hψu
    exact this ▸ inferInstance
  have hsub_u : (PrimeSpectrum.basicOpen g₂₀ : Set (PrimeSpectrum (R₀ ⊗[R₂] A₂))) ⊆
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap (R₀ ⊗[R₂] A₂) (R₀ ⊗[R₁] A₁')))).base := by
    have : Spec.map (CommRingCat.ofHom (algebraMap (R₀ ⊗[R₂] A₂) (R₀ ⊗[R₁] A₁'))) = u := hψu
    rw [this]
    exact hg₂₀_sub
  obtain ⟨eLoc⟩ := algEquiv_localizationAway_of_isOpenImmersion g₂₀ hsub_u
  let eB₁_loc : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] Localization.Away ((1 : R₀) ⊗ₜ[R₁] g₁') :=
    baseChangeLocalizationAwayAlgEquiv
      (AlgEquiv.refl : (R₀ ⊗[R₁] A₁') ≃ₐ[R₀] (R₀ ⊗[R₁] A₁')) g₁'
  let eB₂_loc : (R₀ ⊗[R₂] B₂) ≃ₐ[R₀] Localization.Away ((1 : R₀) ⊗ₜ[R₂] g₂) :=
    baseChangeLocalizationAwayAlgEquiv
      (AlgEquiv.refl : (R₀ ⊗[R₂] A₂) ≃ₐ[R₀] (R₀ ⊗[R₂] A₂)) g₂
  let eB₁_loc' : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] Localization.Away g₁'₀ :=
    hg₁'.ndrec (motive := fun y ↦ (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] Localization.Away y) eB₁_loc
  let eB₂_loc' : (R₀ ⊗[R₂] B₂) ≃ₐ[R₀] Localization.Away g₂₀ :=
    hg₂.ndrec (motive := fun y ↦ (R₀ ⊗[R₂] B₂) ≃ₐ[R₀] Localization.Away y) eB₂_loc
  let θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂) :=
    eB₁_loc'.trans ((eLoc.symm.restrictScalars R₀).trans eB₂_loc'.symm)
  have hv₀₁_B₁ : t₁' z₁' ∈ Set.range (pbLiftTensor (R₀ := R₀) V₁.hom k₁ hk₁_w).base := by
    have hz₁'_mem : z₁' ∈ Set.range jB₁.base := by
      dsimp only [jB₁]
      rw [range_Spec_map_baseChange_localizationAway g₁']
      change (1 : R₀) ⊗ₜ[R₁] g₁' ∉ z₁'.asIdeal
      rw [show (1 : R₀) ⊗ₜ[R₁] g₁' = g₁'₀ from hg₁']
      have : g₂₀ ∉ z₂.asIdeal := hg₂₀_mem
      rw [← huz₁', ← hψu] at this
      exact this
    obtain ⟨z₁'', hz₁''⟩ := hz₁'_mem
    refine ⟨z₁'', ?_⟩
    rw [ht₁''_fac]
    change t₁' (jB₁ z₁'') = t₁' z₁'
    rw [hz₁'']
  have hcomm_u : jB₁ ≫ u = Spec.map (CommRingCat.ofHom θ.symm.toRingHom) ≫ jB₂ := by
    rw [← hψu]
    dsimp only [jB₁, jB₂]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply eB₁_loc'.injective
    have hL : eB₁_loc'
        ((Algebra.TensorProduct.map (AlgHom.id R₀ R₀) (IsScalarTower.toAlgHom R₁ A₁' B₁))
          (ψu_cat.hom x)) =
        algebraMap (R₀ ⊗[R₁] A₁') (Localization.Away g₁'₀) (ψu_cat.hom x) := by
      have hgen : ∀ (y : R₀ ⊗[R₁] A₁') (hy : (1 : R₀) ⊗ₜ[R₁] g₁' = y),
          (hy.ndrec (motive := fun z ↦ (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] Localization.Away z) eB₁_loc)
            ((Algebra.TensorProduct.map (AlgHom.id R₀ R₀) (IsScalarTower.toAlgHom R₁ A₁' B₁))
              (ψu_cat.hom x)) =
          algebraMap (R₀ ⊗[R₁] A₁') (Localization.Away y) (ψu_cat.hom x) := by
        rintro _ rfl
        exact baseChange_localizationAway_refl_comp (R₀ := R₀) g₁' (ψu_cat.hom x)
      exact hgen g₁'₀ hg₁'
    have hR : eB₁_loc'
        (θ.symm ((Algebra.TensorProduct.map (AlgHom.id R₀ R₀)
          (IsScalarTower.toAlgHom R₂ A₂ B₂)) x)) =
        eLoc (algebraMap (R₀ ⊗[R₂] A₂) (Localization.Away g₂₀) x) := by
      have hgen : ∀ (y : R₀ ⊗[R₂] A₂) (hy : (1 : R₀) ⊗ₜ[R₂] g₂ = y),
          (hy.ndrec (motive := fun z ↦ (R₀ ⊗[R₂] B₂) ≃ₐ[R₀] Localization.Away z) eB₂_loc)
            ((Algebra.TensorProduct.map (AlgHom.id R₀ R₀)
              (IsScalarTower.toAlgHom R₂ A₂ B₂)) x) =
          algebraMap (R₀ ⊗[R₂] A₂) (Localization.Away y) x := by
        rintro _ rfl
        exact baseChange_localizationAway_refl_comp (R₀ := R₀) g₂ x
      change eB₁_loc' (eB₁_loc'.symm (eLoc (eB₂_loc' _))) = _
      rw [AlgEquiv.apply_symm_apply]
      dsimp only [eB₂_loc']
      exact congrArg eLoc (hgen g₂₀ hg₂)
    have hmid : algebraMap (R₀ ⊗[R₁] A₁') (Localization.Away g₁'₀) (ψu_cat.hom x) =
        eLoc (algebraMap (R₀ ⊗[R₂] A₂) (Localization.Away g₂₀) x) :=
      (eLoc.commutes x).symm
    exact hL.trans (hmid.trans hR.symm)
  have hcomm_tot : pbLiftTensor (R₀ := R₀) V₁.hom k₁ hk₁_w ≫ αL.hom =
      Spec.map (CommRingCat.ofHom θ.symm.toRingHom) ≫ pbLiftTensor (R₀ := R₀) V₂.hom k₂ hk₂_w := by
    calc pbLiftTensor (R₀ := R₀) V₁.hom k₁ hk₁_w ≫ αL.hom
        = (jB₁ ≫ t₁') ≫ αL.hom := congrArg (· ≫ αL.hom) ht₁''_fac
      _ = jB₁ ≫ (t₁' ≫ αL.hom) := Category.assoc _ _ _
      _ = jB₁ ≫ (u ≫ t₂) := congrArg (jB₁ ≫ ·) hu_comp.symm
      _ = (jB₁ ≫ u) ≫ t₂ := (Category.assoc _ _ _).symm
      _ = (Spec.map (CommRingCat.ofHom θ.symm.toRingHom) ≫ jB₂) ≫ t₂ := congrArg (· ≫ t₂) hcomm_u
      _ = Spec.map (CommRingCat.ofHom θ.symm.toRingHom) ≫ (jB₂ ≫ t₂) := Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom θ.symm.toRingHom) ≫ pbLiftTensor (R₀ := R₀) V₂.hom k₂ hk₂_w :=
          congrArg (Spec.map (CommRingCat.ofHom θ.symm.toRingHom) ≫ ·) ht₂'_fac.symm
  exact ⟨B₁, inferInstance, inferInstance, hB₁_et, B₂, inferInstance, inferInstance, hB₂_et,
    k₁, hk₁_open, hk₁_w, k₂, hk₂_open, hk₂_w, θ, hv₀₁_B₁, hcomm_tot⟩

/-- **Ferrand Lemme 5.2 (common-affine-open shrinking)**: given surjective ring maps `R₁ → R₀`
and `R₂ → R₀`, étale schemes `V₁ / Spec R₁` and `V₂ / Spec R₂`, an isomorphism
`αL : V₁ ×_{R₁} R₀ ≅ V₂ ×_{R₂} R₀` over `Spec R₀`, and a point `v₀₁ ∈ V₁ ×_{R₁} R₀`, there exist
affine étale open neighborhoods `Spec B₁ ↪ V₁` and `Spec B₂ ↪ V₂` whose base changes to `R₀`
contain `v₀₁` and `αL v₀₁` and are identified by an `R₀`-algebra isomorphism
`θ : R₀ ⊗[R₁] B₁ ≃ₐ[R₀] R₀ ⊗[R₂] B₂` compatible with `αL`. -/
lemma ferrand_shrink_common_open
    {R₁ R₂ R₀ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₀]
    [Algebra R₁ R₀] [Algebra R₂ R₀]
    (hp₁₀ : Function.Surjective (algebraMap R₁ R₀))
    (hp₂₀ : Function.Surjective (algebraMap R₂ R₀))
    (V₁ : (Spec (.of R₁)).Etale) (V₂ : (Spec (.of R₂)).Etale)
    (αL : pullback V₁.hom (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))) ≅
      pullback V₂.hom (Spec.map (CommRingCat.ofHom (algebraMap R₂ R₀))))
    (hαL_snd : αL.hom ≫ pullback.snd V₂.hom (Spec.map (CommRingCat.ofHom (algebraMap R₂ R₀))) =
      pullback.snd V₁.hom (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))))
    (v₀₁ : (pullback V₁.hom (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))) : Scheme.{u})) :
    ∃ (B₁ : Type u) (_ : CommRing B₁) (_ : Algebra R₁ B₁) (_ : Algebra.Etale R₁ B₁)
      (B₂ : Type u) (_ : CommRing B₂) (_ : Algebra R₂ B₂) (_ : Algebra.Etale R₂ B₂)
      (k₁ : Spec (.of B₁) ⟶ V₁.left) (_ : IsOpenImmersion k₁)
      (hk₁ : k₁ ≫ V₁.hom = Spec.map (CommRingCat.ofHom (algebraMap R₁ B₁)))
      (k₂ : Spec (.of B₂) ⟶ V₂.left) (_ : IsOpenImmersion k₂)
      (hk₂ : k₂ ≫ V₂.hom = Spec.map (CommRingCat.ofHom (algebraMap R₂ B₂)))
      (θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[R₂] B₂)),
      v₀₁ ∈ Set.range (pbLiftTensor (R₀ := R₀) V₁.hom k₁ hk₁).base ∧
      pbLiftTensor (R₀ := R₀) V₁.hom k₁ hk₁ ≫ αL.hom =
        Spec.map (CommRingCat.ofHom θ.symm.toRingHom) ≫
          pbLiftTensor (R₀ := R₀) V₂.hom k₂ hk₂ := by
  obtain ⟨A₁, _, _, hA₁_et, m₁, hm₁_open, hm₁_w, z₁, hz₁⟩ :=
    ferrand_pick_affine_chart (R₀ := R₀) V₁ v₀₁
  obtain ⟨A₂, _, _, hA₂_et, m₂, hm₂_open, hm₂_w, z₂, hz₂⟩ :=
    ferrand_pick_affine_chart (R₀ := R₀) V₂ (αL.hom v₀₁)
  have hz₁₂ : αL.hom (pbLiftTensor (R₀ := R₀) V₁.hom m₁ hm₁_w z₁) =
      pbLiftTensor (R₀ := R₀) V₂.hom m₂ hm₂_w z₂ := hz₁.symm ▸ hz₂.symm
  obtain ⟨A₁', _, _, hA₁'_et, m₁', hm₁'_open, hm₁'_w, u, hu_open, ψu_cat, z₁',
      hψu, hψu_R₀, hu_comp, huz₁', ht₁'_z₁'⟩ :=
    ferrand_shrink_first_chart hp₁₀ V₁ V₂ αL hαL_snd m₁ hm₁_w m₂ hm₂_w z₁ z₂ hz₁₂
  obtain ⟨B₁, _, _, hB₁_et, B₂, _, _, hB₂_et, k₁, hk₁_open, hk₁_w, k₂, hk₂_open, hk₂_w, θ,
      hv₀₁_B₁, hcomm_tot⟩ :=
    ferrand_shrink_second_chart hp₁₀ hp₂₀ V₁ V₂ αL m₁' hm₁'_w m₂ hm₂_w u ψu_cat hψu hψu_R₀
      hu_comp z₁' z₂ huz₁'
  rw [ht₁'_z₁', hz₁] at hv₀₁_B₁
  exact ⟨B₁, inferInstance, inferInstance, hB₁_et, B₂, inferInstance, inferInstance, hB₂_et,
    k₁, hk₁_open, hk₁_w, k₂, hk₂_open, hk₂_w, θ, hv₀₁_B₁, hcomm_tot⟩

end FerrandShrinking

/-! ### 3. Local Lifting Away From Zero Divisors -/

section LocalLiftAway

/-- If `a` annihilates an ideal `I` of `R`, then
`Localization.Away a ≃ₐ[R] Localization.Away (Ideal.Quotient.mk I a)`. -/
noncomputable def localizationAwayEquivQuotient {R : Type u} [CommRing R]
    (I : Ideal R) (a : R) (hIa : ∀ x ∈ I, a * x = 0) :
    Localization.Away a ≃ₐ[R] Localization.Away (Ideal.Quotient.mk I a) := by
  let R' := R ⧸ I
  let a' : R' := Ideal.Quotient.mk I a
  let fR : R →ₐ[R] Localization.Away a' :=
    (IsScalarTower.toAlgHom R R' (Localization.Away a')).comp (Ideal.Quotient.mkₐ R I)
  have ha'_unit : IsUnit (fR a) := IsLocalization.Away.algebraMap_isUnit a'
  let φ : Localization.Away a →ₐ[R] Localization.Away a' :=
    IsLocalization.Away.liftAlgHom a (f := fR) ha'_unit
  have hker : I ≤ RingHom.ker (algebraMap R (Localization.Away a)) := by
    intro x hx
    rw [RingHom.mem_ker]
    exact (IsLocalization.map_eq_zero_iff (Submonoid.powers a) _ _).mpr
      ⟨⟨a, Submonoid.mem_powers a⟩, hIa x hx⟩
  let fR' : R' →ₐ[R] Localization.Away a :=
    Ideal.Quotient.liftₐ I (Algebra.ofId R (Localization.Away a)) fun x hx ↦ hker hx
  have hfR'_unit : IsUnit (fR' a') := by
    change IsUnit (algebraMap R (Localization.Away a) a)
    exact IsLocalization.Away.algebraMap_isUnit a
  let ψ : Localization.Away a' →ₐ[R] Localization.Away a :=
    IsLocalization.Away.liftAlgHom a' (f := fR') hfR'_unit
  refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers a')
    apply AlgHom.ext
    intro r'
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
    have hψ : ψ (algebraMap R' (Localization.Away a') (Ideal.Quotient.mk I r)) =
        algebraMap R (Localization.Away a) r := by
      dsimp only [ψ]
      rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl
    have hφ : φ (algebraMap R (Localization.Away a) r) =
        algebraMap R' (Localization.Away a') (Ideal.Quotient.mk I r) := by
      dsimp only [φ]
      rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl
    change φ (ψ (algebraMap R' (Localization.Away a') (Ideal.Quotient.mk I r))) = _
    rw [hψ, hφ]; rfl
  · apply IsLocalization.algHom_ext (Submonoid.powers a)
    apply AlgHom.ext
    intro r
    have hφ : φ (algebraMap R (Localization.Away a) r) =
        algebraMap R' (Localization.Away a') (Ideal.Quotient.mk I r) := by
      dsimp only [φ]
      rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl
    have hψ : ψ (algebraMap R' (Localization.Away a') (Ideal.Quotient.mk I r)) =
        algebraMap R (Localization.Away a) r := by
      dsimp only [ψ]
      rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl
    change ψ (φ (algebraMap R (Localization.Away a) r)) = _
    rw [hφ, hψ]; rfl

/-- Principal localization commutes with affine base change: `Spec (S[1/a])` is the pullback of
`Spec S ⟶ Spec R` and `Spec (R[1/a]) ⟶ Spec R`. -/
lemma isPullback_Spec_localizationAway {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (a : R) :
    let aS : S := algebraMap R S a
    let Ra := Localization.Away a
    let Sa := Localization.Away aS
    let φRaSa : Ra →+* Sa :=
      IsLocalization.Away.lift a (g := (algebraMap S Sa).comp (algebraMap R S))
        (IsLocalization.Away.algebraMap_isUnit aS)
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap S Sa)))
      (Spec.map (CommRingCat.ofHom φRaSa))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R Ra))) := by
  intro aS Ra Sa φRaSa
  let fRS : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let jR : Spec (.of Ra) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R Ra))
  let jS : Spec (.of Sa) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom (algebraMap S Sa))
  let fRSa : Spec (.of Sa) ⟶ Spec (.of Ra) := Spec.map (CommRingCat.ofHom φRaSa)
  have haS_eq : (Algebra.TensorProduct.rid R S S) ((1 : S) ⊗ₜ[R] a) = aS := by
    rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
  let eS_Ra : (S ⊗[R] Ra) ≃ₐ[S] Sa :=
    haS_eq.ndrec (motive := fun y ↦ (S ⊗[R] Ra) ≃ₐ[S] Localization.Away y)
      (baseChangeLocalizationAwayAlgEquiv (Algebra.TensorProduct.rid R S S) a)
  let eRing : CommRingCat.of Sa ≅ CommRingCat.of (S ⊗[R] Ra) :=
    eS_Ra.symm.toRingEquiv.toCommRingCatIso
  let ePB : pullback fRS jR ≅ Spec (.of Sa) :=
    pullbackSpecIso R S Ra ≪≫ Scheme.Spec.mapIso eRing.op
  have hfst : ePB.hom ≫ jS = pullback.fst fRS jR := by
    dsimp only [ePB, Iso.trans_hom, Functor.mapIso_hom]
    rw [Category.assoc]
    change (pullbackSpecIso R S Ra).hom ≫ (Spec.map eRing.hom ≫ jS) = pullback.fst fRS jR
    rw [← Spec.map_comp]
    have hring : CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := S) (B := Ra)) =
        CommRingCat.ofHom (algebraMap S Sa) ≫ eRing.hom := by
      apply CommRingCat.hom_ext; ext s
      apply eS_Ra.injective
      change eS_Ra (s ⊗ₜ[R] (1 : Ra)) = eS_Ra (eS_Ra.symm (algebraMap S Sa s))
      rw [AlgEquiv.apply_symm_apply]
      exact eS_Ra.commutes s
    rw [← hring]; exact pullbackSpecIso_hom_fst R S Ra
  have hsnd : ePB.hom ≫ fRSa = pullback.snd fRS jR := by
    dsimp only [ePB, Iso.trans_hom, Functor.mapIso_hom]
    rw [Category.assoc]
    change (pullbackSpecIso R S Ra).hom ≫ (Spec.map eRing.hom ≫ fRSa) = pullback.snd fRS jR
    rw [← Spec.map_comp]
    have hring : CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := Ra)).toRingHom =
        CommRingCat.ofHom φRaSa ≫ eRing.hom := by
      apply CommRingCat.hom_ext
      apply IsLocalization.ringHom_ext (Submonoid.powers a)
      ext r
      apply eS_Ra.injective
      change eS_Ra ((1 : S) ⊗ₜ[R] algebraMap R Ra r) =
        eS_Ra (eS_Ra.symm (φRaSa (algebraMap R Ra r)))
      rw [AlgEquiv.apply_symm_apply, IsLocalization.Away.lift_eq]
      have hbase :=
        baseChangeLocalizationAwayAlgEquiv_apply_tmul
          (Algebra.TensorProduct.rid R S S) a r (1 : S)
      have hbase' : ∀ (y : S) (hy : (Algebra.TensorProduct.rid R S S) ((1 : S) ⊗ₜ[R] a) = y),
          (hy.ndrec (motive := fun z ↦ (S ⊗[R] Ra) ≃ₐ[S] Localization.Away z)
            (baseChangeLocalizationAwayAlgEquiv (Algebra.TensorProduct.rid R S S) a))
            ((1 : S) ⊗ₜ[R] algebraMap R Ra r) =
            algebraMap S (Localization.Away y)
              ((Algebra.TensorProduct.rid R S S) ((1 : S) ⊗ₜ[R] r)) := by
        rintro _ rfl; exact hbase
      dsimp only [eS_Ra]
      rw [hbase' aS haS_eq]
      change algebraMap S Sa ((Algebra.TensorProduct.rid R S S) ((1 : S) ⊗ₜ[R] r)) =
        algebraMap S Sa (algebraMap R S r)
      congr 1
      rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
    rw [← hring]; exact pullbackSpecIso_hom_snd R S Ra
  exact IsPullback.of_iso (IsPullback.of_hasPullback fRS jR) ePB (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simpa [jS] using hfst.symm) (by simpa [fRSa] using hsnd.symm)
    (by simp [fRS]) (by simp [jR])

/-- Pure categorical descent of an étale neighborhood along an open-immersion pullback diagram
when `f'` satisfies essential surjectivity on the small étale site. -/
lemma local_lift_away_categorical
    {S R S' R' Sa Ra C Ca : Scheme.{u}}
    {fRS : S ⟶ R} {f' : S' ⟶ R'} {pC : C ⟶ S} [Etale pC]
    {jR : Ra ⟶ R} {jR' : Ra ⟶ R'} {jS : Sa ⟶ S} {jS' : Sa ⟶ S'}
    {fRSa : Sa ⟶ Ra} {qCa : Ca ⟶ Sa} {jCa : Ca ⟶ C}
    [IsOpenImmersion jR] [IsOpenImmersion jS]
    [IsOpenImmersion jS'] [IsOpenImmersion jCa]
    (hsq_Ca : qCa ≫ jS = jCa ≫ pC)
    (hsq_R' : fRSa ≫ jR' = jS' ≫ f')
    (hpb_RS : IsPullback jS fRSa fRS jR)
    [f'.smallEtaleBaseChange.EssSurj]
    (w : C) (hw_Ca : w ∈ jCa.opensRange) :
    ∃ (U : C.Opens) (_ : w ∈ U) (V : R.Etale),
      Nonempty (fRS.smallEtaleBaseChange.obj V ≅ Etale.mk (U.ι ≫ pC)) := by
  have _ : Etale (qCa ≫ jS) := by rw [hsq_Ca]; infer_instance
  have _ : Etale qCa := Etale.of_comp qCa jS
  let pCa₂ : Ca ⟶ S' := qCa ≫ jS'
  have _ : Etale pCa₂ := inferInstance
  let V' : R'.Etale := f'.smallEtaleBaseChange.objPreimage (Etale.mk pCa₂)
  let eV' : f'.smallEtaleBaseChange.obj V' ≅ Etale.mk pCa₂ :=
    f'.smallEtaleBaseChange.objObjPreimageIso (Etale.mk pCa₂)
  let Va_hom : pullback V'.hom jR' ⟶ Ra := pullback.snd V'.hom jR'
  have _ : Etale Va_hom := MorphismProperty.pullback_snd V'.hom jR' inferInstance
  let V : R.Etale := Etale.mk (Va_hom ≫ jR)
  have hpb_tot : IsPullback
      (pullback.fst Va_hom fRSa) (pullback.snd Va_hom fRSa ≫ jS) V.hom fRS :=
    (IsPullback.of_hasPullback Va_hom fRSa).paste_vert hpb_RS.flip
  let pb1 : IsPullback (pullback.fst Va_hom fRSa ≫ pullback.fst V'.hom jR')
      (pullback.snd Va_hom fRSa) V'.hom (fRSa ≫ jR') :=
    (IsPullback.of_hasPullback Va_hom fRSa).paste_horiz (IsPullback.of_hasPullback V'.hom jR')
  have hpb_V'_jS' : IsPullback (pullback.fst (pullback.snd V'.hom f') jS' ≫ pullback.fst V'.hom f')
      (pullback.snd (pullback.snd V'.hom f') jS') V'.hom (jS' ≫ f') :=
    (IsPullback.of_hasPullback (pullback.snd V'.hom f') jS').paste_horiz
      (IsPullback.of_hasPullback V'.hom f')
  have hcongr_snd : ∀ {A₁ B₁ C₁ : Scheme.{u}} {f₁ f₂ : A₁ ⟶ C₁} {g₁ g₂ : B₁ ⟶ C₁}
      (hf : f₁ = f₂) (hg : g₁ = g₂),
      (pullback.congrHom hf hg).hom ≫ pullback.snd f₂ g₂ = pullback.snd f₁ g₁ := by
    rintro _ _ _ _ _ _ _ rfl rfl; simp
  let e_pb12 : pullback Va_hom fRSa ≅ pullback (pullback.snd V'.hom f') jS' :=
    (pb1.isoPullback ≪≫ pullback.congrHom rfl hsq_R') ≪≫ hpb_V'_jS'.isoPullback.symm
  have he_pb12_snd : e_pb12.hom ≫ pullback.snd (pullback.snd V'.hom f') jS' =
      pullback.snd Va_hom fRSa := by
    dsimp only [e_pb12, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, hpb_V'_jS'.isoPullback_inv_snd, Category.assoc,
      hcongr_snd rfl hsq_R', pb1.isoPullback_hom_snd]
  let eV'_L : pullback V'.hom f' ≅ Ca :=
    Comma.leftIso (f'.smallEtaleBaseChangeCompForgetIso.app V').symm ≪≫
      Comma.leftIso ((Etale.forget _).mapIso eV')
  have heV'_L_w : eV'_L.hom ≫ pCa₂ = pullback.snd V'.hom f' := by
    have h1 : (Comma.leftIso ((Etale.forget _).mapIso eV')).hom ≫ pCa₂ =
        ((Etale.forget _).obj (f'.smallEtaleBaseChange.obj V')).hom :=
      Over.w ((Etale.forget _).mapIso eV').hom
    have h2 : (Comma.leftIso (f'.smallEtaleBaseChangeCompForgetIso.app V').symm).hom ≫
        ((Etale.forget _).obj (f'.smallEtaleBaseChange.obj V')).hom =
        pullback.snd V'.hom f' :=
      Over.w (f'.smallEtaleBaseChangeCompForgetIso.app V').symm.hom
    exact (Category.assoc _ _ _).trans
      ((congrArg ((Comma.leftIso (f'.smallEtaleBaseChangeCompForgetIso.app V').symm).hom ≫ ·)
        h1).trans h2)
  let e_pb23 : pullback (pullback.snd V'.hom f') jS' ≅ pullback pCa₂ jS' :=
    (pullback.congrHom heV'_L_w.symm rfl) ≪≫
      asIso (pullback.map (eV'_L.hom ≫ pCa₂) jS' pCa₂ jS' eV'_L.hom (𝟙 _) (𝟙 _)
        (by simp) (by simp))
  have he_pb23_snd : e_pb23.hom ≫ pullback.snd pCa₂ jS' =
      pullback.snd (pullback.snd V'.hom f') jS' := by
    dsimp only [e_pb23, Iso.trans_hom, asIso_hom]
    rw [Category.assoc, pullback.lift_snd, Category.comp_id, hcongr_snd heV'_L_w.symm rfl]
  have hpb_Ca : IsPullback (𝟙 Ca) qCa pCa₂ jS' := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp [pCa₂])
      (fun s ↦ s.fst) (fun s ↦ by simp) (fun s ↦ ?_) (fun s m hm _ ↦ by simpa using hm))
    have : (s.fst ≫ qCa) ≫ jS' = s.snd ≫ jS' := by
      rw [Category.assoc]; exact s.condition
    exact cancel_mono jS' |>.mp this
  let e_all : pullback V.hom fRS ≅ Ca :=
    ((hpb_tot.isoPullback.symm ≪≫ e_pb12) ≪≫ e_pb23) ≪≫ hpb_Ca.isoPullback.symm
  have he_all_qCa : e_all.hom ≫ qCa = hpb_tot.isoPullback.inv ≫ pullback.snd Va_hom fRSa :=
    (Category.assoc _ _ _).trans <|
      (congrArg (((hpb_tot.isoPullback.inv ≫ e_pb12.hom) ≫ e_pb23.hom) ≫ ·)
        hpb_Ca.isoPullback_inv_snd).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg ((hpb_tot.isoPullback.inv ≫ e_pb12.hom) ≫ ·) he_pb23_snd).trans <|
      (Category.assoc _ _ _).trans (congrArg (hpb_tot.isoPullback.inv ≫ ·) he_pb12_snd)
  have he_all_snd : e_all.hom ≫ (jCa ≫ pC) = pullback.snd V.hom fRS :=
    (congrArg (e_all.hom ≫ ·) hsq_Ca.symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ jS) he_all_qCa).trans <|
      (Category.assoc _ _ _).trans hpb_tot.isoPullback_inv_snd
  let e_iso : fRS.smallEtaleBaseChange.obj V ≅ Etale.mk (jCa.opensRange.ι ≫ pC) :=
    (Etale.forgetFullyFaithful _).preimageIso <|
      (fRS.smallEtaleBaseChangeCompForgetIso.app V) ≪≫
        Over.isoMk (e_all ≪≫ jCa.isoOpensRange) (by
          calc (e_all ≪≫ jCa.isoOpensRange).hom ≫ (jCa.opensRange.ι ≫ pC)
              = e_all.hom ≫ (jCa.isoOpensRange.hom ≫ (jCa.opensRange.ι ≫ pC)) :=
                Category.assoc _ _ _
            _ = e_all.hom ≫ ((jCa.isoOpensRange.hom ≫ jCa.opensRange.ι) ≫ pC) :=
                congrArg (e_all.hom ≫ ·) (Category.assoc _ _ _).symm
            _ = e_all.hom ≫ (jCa ≫ pC) :=
                congrArg (e_all.hom ≫ ·) (congrArg (· ≫ pC) jCa.isoOpensRange_hom_ι)
            _ = pullback.snd V.hom fRS := he_all_snd)
  exact ⟨jCa.opensRange, hw_Ca, V, ⟨e_iso⟩⟩

/-- Local lift on the basic open `D(a)` when `a * b = 0` and essential surjectivity holds on
`R ⧸ span {b}`. -/
lemma local_lift_away_of_mul_eq_zero
    {R S C : Type u} [CommRing R] [CommRing S] [CommRing C]
    [Algebra R S] [Algebra S C] [Algebra.Etale S C]
    {a b : R} (hab : a * b = 0)
    (hEss' : (Spec.map (CommRingCat.ofHom
      (algebraMap (R ⧸ Ideal.span ({b} : Set R))
        (S ⧸ (Ideal.span ({b} : Set R)).map (algebraMap R S))))).smallEtaleBaseChange.EssSurj)
    (w : Spec (.of C))
    (ha_not : a ∉ ((Spec.map (CommRingCat.ofHom (algebraMap R S)))
      ((Spec.map (CommRingCat.ofHom (algebraMap S C))) w)).asIdeal) :
    have _ : Etale (Spec.map (CommRingCat.ofHom (algebraMap S C))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
    ∃ (U : (Spec (.of C)).Opens) (_ : w ∈ U) (V : (Spec (.of R)).Etale),
      Nonempty ((Spec.map (CommRingCat.ofHom (algebraMap R S))).smallEtaleBaseChange.obj V ≅
        Etale.mk (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap S C)))) := by
  have _ : Etale (Spec.map (CommRingCat.ofHom (algebraMap S C))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let I : Ideal R := Ideal.span {b}
  let J : Ideal S := I.map (algebraMap R S)
  let R' := R ⧸ I
  let S' := S ⧸ J
  let aS : S := algebraMap R S a
  let bS : S := algebraMap R S b
  have habS : aS * bS = 0 := by rw [← map_mul, hab, map_zero]
  have hJ_span : J = Ideal.span {bS} := by
    dsimp only [J, I, bS]; rw [Ideal.map_span, Set.image_singleton]
  let aC : C := algebraMap S C aS
  let Ca := Localization.Away aC
  let fRS : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let f' : Spec (.of S') ⟶ Spec (.of R') := Spec.map (CommRingCat.ofHom (algebraMap R' S'))
  let pC : Spec (.of C) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom (algebraMap S C))
  have _ : f'.smallEtaleBaseChange.EssSurj := hEss'
  let Ra := Localization.Away a
  let Sa := Localization.Away aS
  let Ra' := Localization.Away (Ideal.Quotient.mk I a)
  let Sa' := Localization.Away (Ideal.Quotient.mk J aS)
  let eRa : Ra ≃ₐ[R] Ra' := localizationAwayEquivQuotient I a fun x hx ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    calc a * (r * b) = r * (a * b) := by ring
      _ = 0 := by rw [hab, mul_zero]
  let eSa : Sa ≃ₐ[S] Sa' := localizationAwayEquivQuotient J aS fun x hx ↦ by
    rw [hJ_span] at hx
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    calc aS * (s * bS) = s * (aS * bS) := by ring
      _ = 0 := by rw [habS, mul_zero]
  let jR : Spec (.of Ra) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R Ra))
  let jR' : Spec (.of Ra) ⟶ Spec (.of R') :=
    Spec.map (CommRingCat.ofHom (eRa.symm.toRingHom.comp (algebraMap R' Ra')))
  let jS : Spec (.of Sa) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom (algebraMap S Sa))
  let jS' : Spec (.of Sa) ⟶ Spec (.of S') :=
    Spec.map (CommRingCat.ofHom (eSa.symm.toRingHom.comp (algebraMap S' Sa')))
  let φRaSa : Ra →+* Sa :=
    IsLocalization.Away.lift a (g := (algebraMap S Sa).comp (algebraMap R S))
      (IsLocalization.Away.algebraMap_isUnit aS)
  let fRSa : Spec (.of Sa) ⟶ Spec (.of Ra) := Spec.map (CommRingCat.ofHom φRaSa)
  let φSaCa : Sa →+* Ca :=
    IsLocalization.Away.lift aS (g := (algebraMap C Ca).comp (algebraMap S C))
      (IsLocalization.Away.algebraMap_isUnit aC)
  let qCa : Spec (.of Ca) ⟶ Spec (.of Sa) := Spec.map (CommRingCat.ofHom φSaCa)
  let jCa : Spec (.of Ca) ⟶ Spec (.of C) := Spec.map (CommRingCat.ofHom (algebraMap C Ca))
  have _ : IsOpenImmersion jR :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of R) a
  have _ : IsOpenImmersion jS :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of S) aS
  have _ : IsOpenImmersion jCa :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of C) aC
  have _ : IsOpenImmersion jR' := by
    have hfac : jR' = Spec.map (CommRingCat.ofHom eRa.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R' Ra')) := by
      dsimp only [jR']; rw [← Spec.map_comp]; rfl
    have _ : IsIso (CommRingCat.ofHom eRa.symm.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr eRa.symm.bijective
    have _ : IsIso (Spec.map (CommRingCat.ofHom eRa.symm.toRingHom)) :=
      Functor.map_isIso Scheme.Spec (CommRingCat.ofHom eRa.symm.toRingHom).op
    have h1 : IsOpenImmersion (Spec.map (CommRingCat.ofHom eRa.symm.toRingHom)) :=
      MorphismProperty.of_isIso @IsOpenImmersion _
    have h2 : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R' Ra'))) :=
      Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of R') (Ideal.Quotient.mk I a)
    rw [hfac]
    exact MorphismProperty.comp_mem @IsOpenImmersion _ _ h1 h2
  have _ : IsOpenImmersion jS' := by
    have hfac : jS' = Spec.map (CommRingCat.ofHom eSa.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S' Sa')) := by
      dsimp only [jS']; rw [← Spec.map_comp]; rfl
    have _ : IsIso (CommRingCat.ofHom eSa.symm.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr eSa.symm.bijective
    have _ : IsIso (Spec.map (CommRingCat.ofHom eSa.symm.toRingHom)) :=
      Functor.map_isIso Scheme.Spec (CommRingCat.ofHom eSa.symm.toRingHom).op
    have h1 : IsOpenImmersion (Spec.map (CommRingCat.ofHom eSa.symm.toRingHom)) :=
      MorphismProperty.of_isIso @IsOpenImmersion _
    have h2 : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap S' Sa'))) :=
      Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of S') (Ideal.Quotient.mk J aS)
    rw [hfac]
    exact MorphismProperty.comp_mem @IsOpenImmersion _ _ h1 h2
  have hsq_Ca : qCa ≫ jS = jCa ≫ pC := by
    dsimp only [qCa, jS, jCa, pC]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext s
    change φSaCa (algebraMap S Sa s) = algebraMap C Ca (algebraMap S C s)
    exact IsLocalization.Away.lift_eq (S := Sa) aS _ s
  have hsq_R' : fRSa ≫ jR' = jS' ≫ f' := by
    dsimp only [fRSa, jR', jS', f']
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext r
    change φRaSa (eRa.symm (algebraMap R' Ra' (Ideal.Quotient.mk I r))) =
      eSa.symm (algebraMap S' Sa' (Ideal.Quotient.mk J (algebraMap R S r)))
    have h1 : eRa.symm (algebraMap R' Ra' (Ideal.Quotient.mk I r)) = algebraMap R Ra r := by
      apply eRa.injective; rw [AlgEquiv.apply_symm_apply]; exact (eRa.commutes r).symm
    have h2 : eSa.symm (algebraMap S' Sa' (Ideal.Quotient.mk J (algebraMap R S r))) =
        algebraMap S Sa (algebraMap R S r) := by
      apply eSa.injective; rw [AlgEquiv.apply_symm_apply]
      exact (eSa.commutes (algebraMap R S r)).symm
    rw [h1, h2]
    exact IsLocalization.Away.lift_eq (S := Ra) a _ r
  have hpb_RS : IsPullback jS fRSa fRS jR := isPullback_Spec_localizationAway a
  have hw_Ca : w ∈ jCa.opensRange := by
    change w ∈ Set.range (PrimeSpectrum.comap (algebraMap C Ca))
    rw [PrimeSpectrum.localization_away_comap_range Ca aC]
    exact ha_not
  exact local_lift_away_categorical hsq_Ca hsq_R' hpb_RS w hw_Ca

end LocalLiftAway

/-! ### 4. Non-Domain Closed-Quotient Gluing -/

section NondomainGlueHom

/-- Glue compatible ring maps on the two closed quotients `S ⧸ J₁` and `S ⧸ J₂`
(with `J₁ ⊓ J₂ = ⊥` and `J₀ = J₁ ⊔ J₂`) into an `S`-algebra map `ψ : C →ₐ[S] S ⊗[R] B`. -/
theorem nondomain_build_glue_hom
    {R S C B B₁ B₂ : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing B]
    [CommRing B₁] [CommRing B₂] [Algebra R S] [Algebra S C] [Algebra R B]
    [Algebra.Etale R B]
    {I₁ I₂ I₀ : Ideal R} {J₁ J₂ J₀ : Ideal S} {JC₁ JC₂ : Ideal C}
    [Algebra (R ⧸ I₁) (R ⧸ I₀)] [Algebra (R ⧸ I₂) (R ⧸ I₀)]
    [Algebra (R ⧸ I₁) (S ⧸ J₁)] [Algebra (R ⧸ I₂) (S ⧸ J₂)] [Algebra (R ⧸ I₀) (S ⧸ J₀)]
    [Algebra (S ⧸ J₁) (S ⧸ J₀)] [Algebra (S ⧸ J₂) (S ⧸ J₀)]
    [Algebra (R ⧸ I₁) (S ⧸ J₀)] [Algebra (R ⧸ I₂) (S ⧸ J₀)]
    [IsScalarTower R (R ⧸ I₁) (S ⧸ J₁)] [IsScalarTower R (R ⧸ I₂) (S ⧸ J₂)]
    [IsScalarTower (R ⧸ I₁) (R ⧸ I₀) (S ⧸ J₀)] [IsScalarTower (R ⧸ I₂) (R ⧸ I₀) (S ⧸ J₀)]
    [IsScalarTower (R ⧸ I₁) (S ⧸ J₁) (S ⧸ J₀)] [IsScalarTower (R ⧸ I₂) (S ⧸ J₂) (S ⧸ J₀)]
    [IsScalarTower R (R ⧸ I₂) (S ⧸ J₀)]
    [IsScalarTower S (S ⧸ J₁) (S ⧸ J₀)] [IsScalarTower S (S ⧸ J₂) (S ⧸ J₀)]
    [Algebra (R ⧸ I₁) B₁] [Algebra (R ⧸ I₂) B₂]
    (hJ₁₂_inf : J₁ ⊓ J₂ = ⊥) (hJ₀_sup : J₀ = J₁ ⊔ J₂)
    (e₁ : ((R ⧸ I₁) ⊗[R] B) ≃ₐ[R ⧸ I₁] B₁) (e₂ : ((R ⧸ I₂) ⊗[R] B) ≃ₐ[R ⧸ I₂] B₂)
    (θ : ((R ⧸ I₀) ⊗[R ⧸ I₁] B₁) ≃ₐ[R ⧸ I₀] ((R ⧸ I₀) ⊗[R ⧸ I₂] B₂))
    (hθ_B : ∀ b : B, θ (1 ⊗ₜ[R ⧸ I₁] e₁ (1 ⊗ₜ[R] b)) = 1 ⊗ₜ[R ⧸ I₂] e₂ (1 ⊗ₜ[R] b))
    (φ₁_cat : CommRingCat.of (C ⧸ JC₁) ⟶ CommRingCat.of ((S ⧸ J₁) ⊗[R ⧸ I₁] B₁))
    (φ₂_cat : CommRingCat.of (C ⧸ JC₂) ⟶ CommRingCat.of ((S ⧸ J₂) ⊗[R ⧸ I₂] B₂))
    (hφ₁_S : ∀ s : S, φ₁_cat.hom (Ideal.Quotient.mk JC₁ (algebraMap S C s)) =
      Ideal.Quotient.mk J₁ s ⊗ₜ[R ⧸ I₁] (1 : B₁))
    (hφ₂_S : ∀ s : S, φ₂_cat.hom (Ideal.Quotient.mk JC₂ (algebraMap S C s)) =
      Ideal.Quotient.mk J₂ s ⊗ₜ[R ⧸ I₂] (1 : B₂))
    (hring_compat : ∀ c : C,
      ((Algebra.TensorProduct.cancelBaseChange (R ⧸ I₁) (R ⧸ I₀) (S ⧸ J₀) (S ⧸ J₀) B₁).symm.trans
          ((Algebra.TensorProduct.congr AlgEquiv.refl θ).trans
            (Algebra.TensorProduct.cancelBaseChange (R ⧸ I₂) (R ⧸ I₀) (S ⧸ J₀) (S ⧸ J₀) B₂)))
        ((Algebra.TensorProduct.map (IsScalarTower.toAlgHom (R ⧸ I₁) (S ⧸ J₁) (S ⧸ J₀))
            (AlgHom.id (R ⧸ I₁) B₁)).toRingHom
          (φ₁_cat.hom (Ideal.Quotient.mk JC₁ c))) =
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom (R ⧸ I₂) (S ⧸ J₂) (S ⧸ J₀))
          (AlgHom.id (R ⧸ I₂) B₂)).toRingHom
        (φ₂_cat.hom (Ideal.Quotient.mk JC₂ c))) :
    ∃ ψ : C →ₐ[S] (S ⊗[R] B),
      (∀ c : C,
        Algebra.TensorProduct.includeRight (R := S) (A := S ⧸ J₁) (B := S ⊗[R] B) (ψ c) =
        ((Algebra.TensorProduct.cancelBaseChange R S (S ⧸ J₁) (S ⧸ J₁) B).trans
          ((Algebra.TensorProduct.cancelBaseChange R (R ⧸ I₁) (S ⧸ J₁) (S ⧸ J₁) B).symm.trans
            (Algebra.TensorProduct.congr AlgEquiv.refl e₁))).symm
          (φ₁_cat.hom (Ideal.Quotient.mk JC₁ c))) ∧
      (∀ c : C,
        Algebra.TensorProduct.includeRight (R := S) (A := S ⧸ J₂) (B := S ⊗[R] B) (ψ c) =
        ((Algebra.TensorProduct.cancelBaseChange R S (S ⧸ J₂) (S ⧸ J₂) B).trans
          ((Algebra.TensorProduct.cancelBaseChange R (R ⧸ I₂) (S ⧸ J₂) (S ⧸ J₂) B).symm.trans
            (Algebra.TensorProduct.congr AlgEquiv.refl e₂))).symm
          (φ₂_cat.hom (Ideal.Quotient.mk JC₂ c))) := by
  let R₁ := R ⧸ I₁; let R₂ := R ⧸ I₂; let R₀ := R ⧸ I₀
  let S₁ := S ⧸ J₁; let S₂ := S ⧸ J₂; let S₀ := S ⧸ J₀
  have _ : Module.Flat S (S ⊗[R] B) := inferInstance
  let eD₁ : (S₁ ⊗[S] (S ⊗[R] B)) ≃ₐ[S₁] (S₁ ⊗[R₁] B₁) :=
    (Algebra.TensorProduct.cancelBaseChange R S S₁ S₁ B).trans
      ((Algebra.TensorProduct.cancelBaseChange R R₁ S₁ S₁ B).symm.trans
        (Algebra.TensorProduct.congr AlgEquiv.refl e₁))
  let eD₂ : (S₂ ⊗[S] (S ⊗[R] B)) ≃ₐ[S₂] (S₂ ⊗[R₂] B₂) :=
    (Algebra.TensorProduct.cancelBaseChange R S S₂ S₂ B).trans
      ((Algebra.TensorProduct.cancelBaseChange R R₂ S₂ S₂ B).symm.trans
        (Algebra.TensorProduct.congr AlgEquiv.refl e₂))
  let eD₀ : (S₀ ⊗[S] (S ⊗[R] B)) ≃ₐ[S₀] (S₀ ⊗[R₀] (R₀ ⊗[R₂] B₂)) :=
    (Algebra.TensorProduct.cancelBaseChange R S S₀ S₀ B).trans
      ((Algebra.TensorProduct.cancelBaseChange R R₂ S₀ S₀ B).symm.trans
        ((Algebra.TensorProduct.congr AlgEquiv.refl e₂).trans
          (Algebra.TensorProduct.cancelBaseChange R₂ R₀ S₀ S₀ B₂).symm))
  let eS₀_1 := (Algebra.TensorProduct.cancelBaseChange R₁ R₀ S₀ S₀ B₁).symm
  let eS₀_2 := (Algebra.TensorProduct.cancelBaseChange R₂ R₀ S₀ S₀ B₂).symm
  let θS₀ := eS₀_1.trans ((Algebra.TensorProduct.congr AlgEquiv.refl θ).trans eS₀_2.symm)
  let base₁ := Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₁ S₁ S₀) (AlgHom.id R₁ B₁)
  let base₂ := Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₂ S₂ S₀) (AlgHom.id R₂ B₂)
  have hfib := flat_fiberProduct_of_quotient_inf_eq_bot (S := S) (D := S ⊗[R] B) hJ₁₂_inf hJ₀_sup
  let π₁ : (S ⊗[R] B) →ₐ[S] S₁ ⊗[S] (S ⊗[R] B) := Algebra.TensorProduct.includeRight
  let π₂ : (S ⊗[R] B) →ₐ[S] S₂ ⊗[S] (S ⊗[R] B) := Algebra.TensorProduct.includeRight
  let q₁ : S₁ ⊗[S] (S ⊗[R] B) →ₐ[S] S₀ ⊗[S] (S ⊗[R] B) :=
    Algebra.TensorProduct.map (Ideal.Quotient.factorₐ S (hJ₀_sup ▸ le_sup_left)) (AlgHom.id S _)
  let q₂ : S₂ ⊗[S] (S ⊗[R] B) →ₐ[S] S₀ ⊗[S] (S ⊗[R] B) :=
    Algebra.TensorProduct.map (Ideal.Quotient.factorₐ S (hJ₀_sup ▸ le_sup_right)) (AlgHom.id S _)
  have heD₀_q₁ : ∀ y₁ : S₁ ⊗[S] (S ⊗[R] B), eD₀ (q₁ y₁) = eS₀_2 (θS₀ (base₁ (eD₁ y₁))) := by
    intro y₁
    refine TensorProduct.inductionOn y₁ (fun s₁ d ↦ ?_)
      (fun _ _ hu hv ↦ by simp only [map_add, hu, hv])
    refine TensorProduct.inductionOn d (fun s b ↦ ?_) (fun _ _ hu hv ↦ by
      simp only [TensorProduct.tmul_add, map_add, hu, hv])
    obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective s₁
    have hs : algebraMap S₁ S₀ (s • Ideal.Quotient.mk J₁ x₁) = s • Ideal.Quotient.mk J₀ x₁ := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      exact congrArg₂ (· * ·) (IsScalarTower.algebraMap_apply S S₁ S₀ s).symm
        (IsScalarTower.algebraMap_apply S S₁ S₀ x₁).symm
    have hLHS : eD₀ (q₁ (Ideal.Quotient.mk J₁ x₁ ⊗ₜ[S] (s ⊗ₜ[R] b))) =
        (s • Ideal.Quotient.mk J₀ x₁) ⊗ₜ[R₀] (1 ⊗ₜ[R₂] e₂ (1 ⊗ₜ[R] b)) := by
      dsimp only [eD₀, q₁]
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.trans_apply,
        AlgEquiv.trans_apply, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_tmul,
        Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.cancelBaseChange_symm_tmul]; rfl
    have hRHS : eS₀_2 (θS₀ (base₁ (eD₁ (Ideal.Quotient.mk J₁ x₁ ⊗ₜ[S] (s ⊗ₜ[R] b))))) =
        (s • Ideal.Quotient.mk J₀ x₁) ⊗ₜ[R₀] θ (1 ⊗ₜ[R₁] e₁ (1 ⊗ₜ[R] b)) := by
      dsimp only [θS₀, eS₀_1, eD₁, base₁]
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
        AlgEquiv.trans_apply, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_tmul,
        Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.map_tmul]
      exact congrArg (· ⊗ₜ[R₀] _) hs
    rw [hLHS, hRHS, hθ_B b]
  have heD₀_q₂ : ∀ y₂ : S₂ ⊗[S] (S ⊗[R] B), eD₀ (q₂ y₂) = eS₀_2 (base₂ (eD₂ y₂)) := by
    intro y₂
    refine TensorProduct.inductionOn y₂ (fun s₂ d ↦ ?_)
      (fun _ _ hu hv ↦ by simp only [map_add, hu, hv])
    refine TensorProduct.inductionOn d (fun s b ↦ ?_) (fun _ _ hu hv ↦ by
      simp only [TensorProduct.tmul_add, map_add, hu, hv])
    obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective s₂
    have hs : algebraMap S₂ S₀ (s • Ideal.Quotient.mk J₂ x₂) = s • Ideal.Quotient.mk J₀ x₂ := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      exact congrArg₂ (· * ·) (IsScalarTower.algebraMap_apply S S₂ S₀ s).symm
        (IsScalarTower.algebraMap_apply S S₂ S₀ x₂).symm
    dsimp only [eD₀, eD₂, eS₀_2, q₂, base₂]
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_tmul,
      Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
      AlgEquiv.trans_apply, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_tmul,
      Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.cancelBaseChange_symm_tmul]
    exact congrArg (· ⊗ₜ[R₀] _) hs.symm
  have hψ_exists : ∀ c : C, ∃ d : S ⊗[R] B,
      π₁ d = eD₁.symm (φ₁_cat.hom (Ideal.Quotient.mk JC₁ c)) ∧
      π₂ d = eD₂.symm (φ₂_cat.hom (Ideal.Quotient.mk JC₂ c)) := fun c ↦
    hfib.2 _ _ (eD₀.injective (by
      rw [heD₀_q₁, heD₀_q₂, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
      exact congrArg eS₀_2 (hring_compat c)))
  let ψ_fn : C → S ⊗[R] B := fun c ↦ Classical.choose (hψ_exists c)
  have hψ₁ : ∀ c : C, π₁ (ψ_fn c) = eD₁.symm (φ₁_cat.hom (Ideal.Quotient.mk JC₁ c)) :=
    fun c ↦ (Classical.choose_spec (hψ_exists c)).1
  have hψ₂ : ∀ c : C, π₂ (ψ_fn c) = eD₂.symm (φ₂_cat.hom (Ideal.Quotient.mk JC₂ c)) :=
    fun c ↦ (Classical.choose_spec (hψ_exists c)).2
  let ψ : C →ₐ[S] (S ⊗[R] B) := {
    toFun := ψ_fn
    map_one' := hfib.1 _ _
      (by change π₁ (ψ_fn 1) = π₁ 1; rw [hψ₁, map_one, map_one, map_one, map_one])
      (by change π₂ (ψ_fn 1) = π₂ 1; rw [hψ₂, map_one, map_one, map_one, map_one])
    map_mul' := fun x y ↦ hfib.1 _ _
      (by change π₁ (ψ_fn (x * y)) = π₁ (ψ_fn x * ψ_fn y)
          rw [hψ₁, map_mul, map_mul, map_mul, map_mul, ← hψ₁ x, ← hψ₁ y])
      (by change π₂ (ψ_fn (x * y)) = π₂ (ψ_fn x * ψ_fn y)
          rw [hψ₂, map_mul, map_mul, map_mul, map_mul, ← hψ₂ x, ← hψ₂ y])
    map_zero' := hfib.1 _ _
      (by change π₁ (ψ_fn 0) = π₁ 0; rw [hψ₁, map_zero, map_zero, map_zero, map_zero])
      (by change π₂ (ψ_fn 0) = π₂ 0; rw [hψ₂, map_zero, map_zero, map_zero, map_zero])
    map_add' := fun x y ↦ hfib.1 _ _
      (by change π₁ (ψ_fn (x + y)) = π₁ (ψ_fn x + ψ_fn y)
          rw [hψ₁, map_add, map_add, map_add, map_add, ← hψ₁ x, ← hψ₁ y])
      (by change π₂ (ψ_fn (x + y)) = π₂ (ψ_fn x + ψ_fn y)
          rw [hψ₂, map_add, map_add, map_add, map_add, ← hψ₂ x, ← hψ₂ y])
    commutes' := fun s ↦ hfib.1 _ _
      (by change π₁ (ψ_fn (algebraMap S C s)) = π₁ (algebraMap S (S ⊗[R] B) s)
          rw [hψ₁, hφ₁_S]; apply eD₁.injective; rw [AlgEquiv.apply_symm_apply]
          change Ideal.Quotient.mk J₁ s ⊗ₜ[R₁] (1 : B₁) = eD₁ ((1 : S₁) ⊗ₜ[S] (s ⊗ₜ[R] (1 : B)))
          dsimp only [eD₁]; rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply,
            Algebra.TensorProduct.cancelBaseChange_tmul,
            Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
            Algebra.TensorProduct.map_tmul, Algebra.smul_def, mul_one,
            ← Algebra.TensorProduct.one_def, map_one]; rfl)
      (by change π₂ (ψ_fn (algebraMap S C s)) = π₂ (algebraMap S (S ⊗[R] B) s)
          rw [hψ₂, hφ₂_S]; apply eD₂.injective; rw [AlgEquiv.apply_symm_apply]
          change Ideal.Quotient.mk J₂ s ⊗ₜ[R₂] (1 : B₂) = eD₂ ((1 : S₂) ⊗ₜ[S] (s ⊗ₜ[R] (1 : B)))
          dsimp only [eD₂]; rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply,
            Algebra.TensorProduct.cancelBaseChange_tmul,
            Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
            Algebra.TensorProduct.map_tmul, Algebra.smul_def, mul_one,
            ← Algebra.TensorProduct.one_def, map_one]; rfl)
  }
  exact ⟨ψ, hψ₁, hψ₂⟩

end NondomainGlueHom

end AlgebraicGeometry.Scheme.Hom
