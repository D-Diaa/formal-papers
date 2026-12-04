/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.EtaleGlue
public import TauCeti.AlgebraicGeometry.Frobenius.Iterate
import PaperLib.RepresentationTheory.ModPGeometricSatake.EtaleFerrand
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

/-!
# Topological invariance for Frobenius morphisms, birational conductors, and Noetherian domains

This module develops the Frobenius, fraction-field, birational-conductor, and Noetherian-domain
steps of Grothendieck's topological invariance of the small étale site, proved purely under
standard Lean axioms:

1. **Affine étale base change and localization helpers**
   (`smallEtaleBaseChange_Spec_iso_of_algEquiv`, `algebra_etale_localizationAway`,
   `baseChangeLocalizationAwayAlgEquiv`, `baseChangeLocalizationAwayAlgEquiv_apply_tmul`,
   `universallyInjective_of_comp`, `algEquiv_localizationAway_of_isOpenImmersion`,
   `local_lift_of_openImmersion_algEquiv`): identifying base changes and principal localizations
   of affine étale morphisms and open immersions.
2. **Iterated Frobenius and `p^e`-power invariance**
   (`essSurj_smallEtaleBaseChange_iterateFrobenius`,
   `essSurj_smallEtaleBaseChange_Spec_of_pow_mem`): essential surjectivity of
   `smallEtaleBaseChange` for iterated absolute Frobenius morphisms and characteristic-`p`
   extensions `T ↪ S` with `s ^ (p ^ e) ∈ T`.
3. **Fraction field pure inseparability** (`isPurelyInseparable_fractionRing_of_uh`): for an
   injective affine universal homeomorphism `R ↪ S` of domains, the induced fraction-field
   extension `FractionRing R →+* FractionRing S` is purely inseparable.
4. **Birational conductor reduction and Noetherian domain case**
   (`essSurj_smallEtaleBaseChange_Spec_of_birational`,
   `essSurj_smallEtaleBaseChange_Spec_of_domain`): conductor-ideal Ferrand patching for birational
   finite universal homeomorphisms and the prime/zero characteristic reduction for Noetherian
   domains.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-! ### 1. Reusable Affine Étale Base-Change and Localization Helpers -/

section AffineEtaleHelpers

/-- Base-changing `Spec B ⟶ Spec R` along `Spec S ⟶ Spec R` produces `Spec C ⟶ Spec S` whenever
`S ⊗[R] B ≃ₐ[S] C`. -/
lemma smallEtaleBaseChange_Spec_iso_of_algEquiv
    {R S B C : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
    [Algebra R S] [Algebra R B] [Algebra S C] [Algebra.Etale R B]
    (e : (S ⊗[R] B) ≃ₐ[S] C) :
    have _ : Etale (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
    have _ : Etale (Spec.map (CommRingCat.ofHom (algebraMap S C))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
        (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_equiv e))
    Nonempty ((Spec.map (CommRingCat.ofHom (algebraMap R S))).smallEtaleBaseChange.obj
        (Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R B)))) ≅
      Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap S C)))) := by
  have _ : Etale (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have _ : Etale (Spec.map (CommRingCat.ofHom (algebraMap S C))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_equiv e))
  let f : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let pB : Spec (.of B) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R B))
  let pC : Spec (.of C) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom (algebraMap S C))
  let eRingEquiv : (B ⊗[R] S) ≃+* C :=
    (Algebra.TensorProduct.comm R B S).toRingEquiv.trans e.toRingEquiv
  let eRing : CommRingCat.of C ≅ CommRingCat.of (B ⊗[R] S) :=
    eRingEquiv.toCommRingCatIso.symm
  let ePB : pullback pB f ≅ Spec (.of C) :=
    pullbackSpecIso R B S ≪≫ Scheme.Spec.mapIso eRing.op
  have hePB : ePB.hom ≫ pC = pullback.snd pB f := by
    change (pullbackSpecIso R B S).hom ≫ Spec.map eRing.hom ≫ pC = pullback.snd pB f
    rw [← Spec.map_comp]
    have hring :
        CommRingCat.ofHom (R := CommRingCat.of S) (S := CommRingCat.of (B ⊗[R] S))
          (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := S)).toRingHom =
        CommRingCat.ofHom (algebraMap S C) ≫ eRing.hom := by
      apply CommRingCat.hom_ext
      ext s
      apply eRingEquiv.injective
      change eRingEquiv ((1 : B) ⊗ₜ[R] s) = eRingEquiv (eRingEquiv.symm (algebraMap S C s))
      rw [eRingEquiv.apply_symm_apply]
      change e (s ⊗ₜ[R] (1 : B)) = algebraMap S C s
      exact e.commutes s
    rw [← hring]
    exact pullbackSpecIso_hom_snd R B S
  exact ⟨(Etale.forgetFullyFaithful _).preimageIso <|
    (f.smallEtaleBaseChangeCompForgetIso.app (Etale.mk pB)) ≪≫ Over.isoMk ePB hePB⟩

/-- Principal localization preserves `Algebra.Etale`. -/
lemma algebra_etale_localizationAway {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.Etale R A] (a : A) : Algebra.Etale R (Localization.Away a) :=
  inferInstance

/-- Base-changing a principal localization `Localization.Away a` along `R → R₀` via an
identification `e : R₀ ⊗[R] A ≃ₐ[R₀] A₀` yields `Localization.Away (e (1 ⊗ₜ a))`. -/
noncomputable def baseChangeLocalizationAwayAlgEquiv
    {R R₀ A A₀ : Type u} [CommRing R] [CommRing R₀] [CommRing A] [CommRing A₀]
    [Algebra R R₀] [Algebra R A] [Algebra R₀ A₀]
    (e : (R₀ ⊗[R] A) ≃ₐ[R₀] A₀) (a : A) :
    (R₀ ⊗[R] Localization.Away a) ≃ₐ[R₀] Localization.Away (e (1 ⊗ₜ[R] a)) := by
  let a₀ : A₀ := e (1 ⊗ₜ[R] a)
  let _ : Algebra R A₀ := ((algebraMap R₀ A₀).comp (algebraMap R R₀)).toAlgebra
  have _ : IsScalarTower R R₀ A₀ := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower R R₀ (Localization.Away a₀) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R A₀ (Localization.Away a₀),
        IsScalarTower.algebraMap_apply R R₀ A₀,
        ← IsScalarTower.algebraMap_apply R₀ A₀ (Localization.Away a₀)]
  let iA : A →ₐ[R] Localization.Away a₀ :=
    (IsScalarTower.toAlgHom R A₀ (Localization.Away a₀)).comp
      ((e.toAlgHom.restrictScalars R).comp
        (Algebra.TensorProduct.includeRight (R := R) (A := R₀) (B := A)))
  have ha_unit : IsUnit (iA a) := by
    change IsUnit (algebraMap A₀ (Localization.Away a₀) a₀)
    exact IsLocalization.Away.algebraMap_isUnit a₀
  let φR : Localization.Away a →ₐ[R] Localization.Away a₀ :=
    IsLocalization.Away.liftAlgHom a (f := iA) ha_unit
  let φ : (R₀ ⊗[R] Localization.Away a) →ₐ[R₀] Localization.Away a₀ :=
    Algebra.TensorProduct.lift (Algebra.ofId R₀ (Localization.Away a₀)) φR
      (fun _ _ ↦ mul_comm _ _)
  let iA₀ : A₀ →ₐ[R₀] (R₀ ⊗[R] Localization.Away a) :=
    (Algebra.TensorProduct.map (AlgHom.id R₀ R₀)
      (IsScalarTower.toAlgHom R A (Localization.Away a))).comp e.symm.toAlgHom
  have ha₀_unit : IsUnit (iA₀ a₀) := by
    have hval : iA₀ a₀ = (1 : R₀) ⊗ₜ[R] algebraMap A (Localization.Away a) a := by
      dsimp only [iA₀, a₀]
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
      rfl
    rw [hval]
    exact (IsLocalization.Away.algebraMap_isUnit a).map
      (Algebra.TensorProduct.includeRight (R := R) (A := R₀) (B := Localization.Away a))
  let ψ : Localization.Away a₀ →ₐ[R₀] (R₀ ⊗[R] Localization.Away a) :=
    IsLocalization.Away.liftAlgHom a₀ (f := iA₀) ha₀_unit
  refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers a₀)
    apply AlgHom.ext
    intro x
    obtain ⟨t, rfl⟩ := e.surjective x
    change φ (ψ (algebraMap A₀ (Localization.Away a₀) (e t))) =
      algebraMap A₀ (Localization.Away a₀) (e t)
    rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
    refine TensorProduct.inductionOn t (fun r₀ xA ↦ ?_) (fun u v hu hv ↦ by
      simp only [map_add, hu, hv])
    have hi : iA₀ (e (r₀ ⊗ₜ[R] xA)) = r₀ ⊗ₜ[R] algebraMap A (Localization.Away a) xA := by
      dsimp only [iA₀]
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
      rfl
    change φ (iA₀ (e (r₀ ⊗ₜ[R] xA))) = _
    rw [hi]
    change algebraMap R₀ (Localization.Away a₀) r₀ * φR (algebraMap A (Localization.Away a) xA) =
      algebraMap A₀ (Localization.Away a₀) (e (r₀ ⊗ₜ[R] xA))
    rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
    change algebraMap A₀ (Localization.Away a₀) (algebraMap R₀ A₀ r₀) *
        algebraMap A₀ (Localization.Away a₀) (e (1 ⊗ₜ[R] xA)) =
      algebraMap A₀ (Localization.Away a₀) (e (r₀ ⊗ₜ[R] xA))
    rw [← map_mul, ← Algebra.smul_def, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · refine Algebra.TensorProduct.ext (by ext) ?_
    apply IsLocalization.algHom_ext (Submonoid.powers a)
    apply AlgHom.ext
    intro xA
    change ψ (φ (1 ⊗ₜ[R] algebraMap A (Localization.Away a) xA)) =
      1 ⊗ₜ[R] algebraMap A (Localization.Away a) xA
    have h1 : φ (1 ⊗ₜ[R] algebraMap A (Localization.Away a) xA) =
        algebraMap A₀ (Localization.Away a₀) (e (1 ⊗ₜ[R] xA)) := by
      change algebraMap R₀ (Localization.Away a₀) 1 * φR (algebraMap A (Localization.Away a) xA) = _
      rw [map_one, one_mul, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
      rfl
    rw [h1, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
    change iA₀ (e (1 ⊗ₜ[R] xA)) = _
    dsimp only [iA₀]
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    rfl

/-- Evaluation of `baseChangeLocalizationAwayAlgEquiv` on a pure tensor
`r₀ ⊗ₜ algebraMap A (Localization.Away a) x`. -/
lemma baseChangeLocalizationAwayAlgEquiv_apply_tmul
    {R R₀ A A₀ : Type u} [CommRing R] [CommRing R₀] [CommRing A] [CommRing A₀]
    [Algebra R R₀] [Algebra R A] [Algebra R₀ A₀]
    (e : (R₀ ⊗[R] A) ≃ₐ[R₀] A₀) (a x : A) (r₀ : R₀) :
    baseChangeLocalizationAwayAlgEquiv e a (r₀ ⊗ₜ[R] algebraMap A (Localization.Away a) x) =
      algebraMap A₀ (Localization.Away (e (1 ⊗ₜ[R] a))) (e (r₀ ⊗ₜ[R] x)) := by
  let a₀ : A₀ := e (1 ⊗ₜ[R] a)
  let _ : Algebra R A₀ := ((algebraMap R₀ A₀).comp (algebraMap R R₀)).toAlgebra
  have _ : IsScalarTower R R₀ A₀ := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower R R₀ (Localization.Away a₀) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R A₀ (Localization.Away a₀),
        IsScalarTower.algebraMap_apply R R₀ A₀,
        ← IsScalarTower.algebraMap_apply R₀ A₀ (Localization.Away a₀)]
  let iA : A →ₐ[R] Localization.Away a₀ :=
    (IsScalarTower.toAlgHom R A₀ (Localization.Away a₀)).comp
      ((e.toAlgHom.restrictScalars R).comp
        (Algebra.TensorProduct.includeRight (R := R) (A := R₀) (B := A)))
  have ha_unit : IsUnit (iA a) := by
    change IsUnit (algebraMap A₀ (Localization.Away a₀) a₀)
    exact IsLocalization.Away.algebraMap_isUnit a₀
  change algebraMap R₀ (Localization.Away a₀) r₀ *
      IsLocalization.Away.liftAlgHom a (f := iA) ha_unit
        (algebraMap A (Localization.Away a) x) = _
  rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  change algebraMap A₀ (Localization.Away a₀) (algebraMap R₀ A₀ r₀) *
      algebraMap A₀ (Localization.Away a₀) (e (1 ⊗ₜ[R] x)) = _
  rw [← map_mul, ← Algebra.smul_def, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Left cancellation for `UniversallyInjective`: if `f ≫ g` is universally injective, so is `f`. -/
lemma universallyInjective_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [hfg : UniversallyInjective (f ≫ g)] : UniversallyInjective f := by
  have h : ∀ (K : Type u) [Field K], Function.Injective (fun u : Spec (.of K) ⟶ X ↦ u ≫ (f ≫ g)) :=
    ((tfae_universallyInjective (f ≫ g)).out 1 2).mp hfg
  exact ((tfae_universallyInjective f).out 1 2).mpr fun K inst x y hxy ↦
    @h K inst x y (by dsimp only at hxy ⊢; rw [← Category.assoc, hxy, Category.assoc])

/-- If `Spec B ⟶ Spec A` is an open immersion of affine schemes whose range contains the basic
open `D(a)`, then the induced map `Localization.Away a →ₐ[A] Localization.Away (algebraMap A B a)`
is an `A`-algebra isomorphism. -/
lemma algEquiv_localizationAway_of_isOpenImmersion
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    (a : A)
    (hsub : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ⊆
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap A B))).base) :
    Nonempty (Localization.Away a ≃ₐ[A] Localization.Away (algebraMap A B a)) := by
  let b : B := algebraMap A B a
  let φ : Localization.Away a →ₐ[A] Localization.Away b :=
    IsLocalization.Away.liftAlgHom a
      (f := Algebra.ofId A (Localization.Away b))
      (by
        change IsUnit (algebraMap A (Localization.Away b) a)
        rw [IsScalarTower.algebraMap_apply A B (Localization.Away b)]
        exact IsLocalization.Away.algebraMap_isUnit b)
  let jA : Spec (.of (Localization.Away a)) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))
  let jB : Spec (.of (Localization.Away b)) ⟶ Spec (.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away b)))
  let j : Spec (.of B) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A B))
  let f : Spec (.of (Localization.Away b)) ⟶ Spec (.of (Localization.Away a)) :=
    Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hcomm : f ≫ jA = jB ≫ j := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext x
    change φ (algebraMap A (Localization.Away a) x) =
      algebraMap B (Localization.Away b) (algebraMap A B x)
    rw [φ.commutes, IsScalarTower.algebraMap_apply A B (Localization.Away b)]
  have _ : IsOpenImmersion jA :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of A) a
  have _ : IsOpenImmersion jB :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of B) b
  have hjbj_open : IsOpenImmersion (jB ≫ j) := inferInstance
  have _ : IsOpenImmersion (f ≫ jA) := by rw [hcomm]; exact hjbj_open
  have _ : Etale (f ≫ jA) := inferInstance
  have _ : Etale f := Etale.of_comp f jA
  have _ : UniversallyInjective (f ≫ jA) := inferInstance
  have _ : UniversallyInjective f := universallyInjective_of_comp f jA
  have hf_surj : Surjective f := by
    rw [surjective_iff]
    intro x
    have hy : jA x ∈ Set.range j.base := by
      apply hsub
      rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away a) a]
      exact ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hy
    have hb_not_mem : b ∉ z.asIdeal := by
      have ha_not_mem : a ∉ (jA x).asIdeal := by
        have hmem : jA x ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
          rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away a) a]
          exact ⟨x, rfl⟩
        exact hmem
      rw [← hz] at ha_not_mem
      exact ha_not_mem
    have hz_in : z ∈ Set.range jB.base := by
      change z ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away b)))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away b) b]
      exact hb_not_mem
    obtain ⟨w, hw⟩ := hz_in
    refine ⟨w, ?_⟩
    apply jA.isOpenEmbedding.injective
    have h1 : jA (f w) = (f ≫ jA) w := rfl
    rw [h1, hcomm]
    change j (jB w) = jA x
    rw [hw, hz]
  have _ : IsIso (Scheme.Spec.map (CommRingCat.ofHom φ.toRingHom).op) :=
    isIso_of_etale_of_universallyInjective_of_surjective f
  have _ : IsIso (CommRingCat.ofHom φ.toRingHom).op :=
    isIso_of_fully_faithful Scheme.Spec (CommRingCat.ofHom φ.toRingHom).op
  have _ : IsIso (CommRingCat.ofHom φ.toRingHom) := isIso_of_op (CommRingCat.ofHom φ.toRingHom)
  have hbij : Function.Bijective φ :=
    (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom φ.toRingHom)).mp inferInstance
  exact ⟨AlgEquiv.ofBijective φ hbij⟩

/-- Given a local lift via an open immersion `j : Spec (.of B₂) ⟶ Spec (.of C)` over `Spec (.of T)`
with `w ∈ j.opensRange` and `e : T ⊗[R] B ≃ₐ[T] B₂`, produce the local lift required by
`essSurj_smallEtaleBaseChange_of_local_lifts`. -/
lemma local_lift_of_openImmersion_algEquiv
    {R T C B B₂ : Type u} [CommRing R] [CommRing T] [CommRing C] [CommRing B] [CommRing B₂]
    [Algebra R T] [Algebra R B] [Algebra T B₂] [Algebra.Etale R B]
    (p₀ : Spec (.of C) ⟶ Spec (.of T)) [Etale p₀]
    (j : Spec (.of B₂) ⟶ Spec (.of C)) [IsOpenImmersion j]
    (hj_w : j ≫ p₀ = Spec.map (CommRingCat.ofHom (algebraMap T B₂)))
    (e : (T ⊗[R] B) ≃ₐ[T] B₂) (w : Spec (.of C)) (hw : w ∈ j.opensRange) :
    ∃ (U : (Spec (.of C)).Opens) (_ : w ∈ U) (V : (Spec (.of R)).Etale),
      Nonempty ((Spec.map (CommRingCat.ofHom (algebraMap R T))).smallEtaleBaseChange.obj V ≅
        Etale.mk (U.ι ≫ p₀)) := by
  have _ : Etale (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have _ : Etale (Spec.map (CommRingCat.ofHom (algebraMap T B₂))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_equiv e))
  obtain ⟨e1⟩ := smallEtaleBaseChange_Spec_iso_of_algEquiv (R := R) (S := T) e
  let U : (Spec (.of C)).Opens := j.opensRange
  let e2 : Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap T B₂))) ≅ Etale.mk (U.ι ≫ p₀) :=
    (Etale.forgetFullyFaithful _).preimageIso <|
      Over.isoMk j.isoOpensRange (by
        change j.isoOpensRange.hom ≫ U.ι ≫ p₀ = Spec.map (CommRingCat.ofHom (algebraMap T B₂))
        rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, hj_w])
  exact ⟨U, hw, Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))), ⟨e1 ≪≫ e2⟩⟩

end AffineEtaleHelpers

/-! ### 2. Iterated Frobenius and `p^e`-Power Invariance -/

section FrobeniusInvariance

/-- **Topological invariance for iterated absolute Frobenius**: for a scheme `S` of char `p`
and `n : ℕ`, `(S.iterateFrobenius p hS n).smallEtaleBaseChange` is essentially surjective. -/
theorem essSurj_smallEtaleBaseChange_iterateFrobenius (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) :
    (S.iterateFrobenius p hS n).smallEtaleBaseChange.EssSurj := by
  let F := S.iterateFrobenius p hS n
  refine ⟨fun W ↦ ?_⟩
  have _ : Etale W.hom := W.prop
  let φ : W.left ⟶ pullback W.hom F := W.hom.iterateRelativeFrobenius p hS n
  have hφ_snd : φ ≫ pullback.snd W.hom F = W.hom := W.hom.iterateRelativeFrobenius_snd p hS n
  have _ : Etale (pullback.snd W.hom F) := inferInstance
  have _ : Etale (φ ≫ pullback.snd W.hom F) := by rw [hφ_snd]; exact W.prop
  have _ : Etale φ := Etale.of_comp φ (pullback.snd W.hom F)
  have _ : IsUniversalHomeomorphism φ :=
    Scheme.Hom.isUniversalHomeomorphism_iterateRelativeFrobenius W.hom p hS n
  have hφ_iso : IsIso φ := isIso_of_etale_of_universallyInjective_of_surjective φ
  let e : F.smallEtaleBaseChange.obj W ≅ W :=
    (Etale.forgetFullyFaithful S).preimageIso <|
      (F.smallEtaleBaseChangeCompForgetIso.app W) ≪≫
        (Over.isoMk (@asIso _ _ _ _ φ hφ_iso) hφ_snd).symm
  exact ⟨W, ⟨e⟩⟩

/-- If `T ↪ S` is an injective homomorphism of characteristic-`p` rings such that `s ^ (p ^ e)` lies
in the image of `T` for every `s : S`, then `(Spec.map (algebraMap T S)).smallEtaleBaseChange` is
essentially surjective. -/
theorem essSurj_smallEtaleBaseChange_Spec_of_pow_mem
    {T S : Type u} [CommRing T] [CommRing S] [Algebra T S]
    (p : ℕ) [Fact p.Prime] [CharP S p] (e : ℕ)
    (hinj : Function.Injective (algebraMap T S))
    (hpow : ∀ s : S, s ^ (p ^ e) ∈ Set.range (algebraMap T S)) :
    (Spec.map (CommRingCat.ofHom (algebraMap T S))).smallEtaleBaseChange.EssSurj := by
  let g : S →+* T := {
    toFun := fun s ↦ Classical.choose (hpow s)
    map_one' := hinj (by
      rw [Classical.choose_spec (hpow 1), one_pow, map_one])
    map_mul' := fun x y ↦ hinj (by
      rw [map_mul, Classical.choose_spec (hpow (x * y)), Classical.choose_spec (hpow x),
        Classical.choose_spec (hpow y), mul_pow])
    map_zero' := hinj (by
      rw [Classical.choose_spec (hpow 0), map_zero,
        zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)])
    map_add' := fun x y ↦ hinj (by
      rw [map_add, Classical.choose_spec (hpow (x + y)), Classical.choose_spec (hpow x),
        Classical.choose_spec (hpow y), add_pow_char_pow])
  }
  have hg : ∀ s : S, algebraMap T S (g s) = s ^ (p ^ e) := fun s ↦ Classical.choose_spec (hpow s)
  let f₁ : Spec (.of S) ⟶ Spec (.of T) := Spec.map (CommRingCat.ofHom (algebraMap T S))
  let f₂ : Spec (.of T) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom g)
  have hcomp : f₁ ≫ f₂ =
      (Spec (.of S)).iterateFrobenius p (Scheme.natCast_spec_eq_zero (CommRingCat.of S)) e := by
    rw [← Spec.map_comp, ← Scheme.Spec_map_iterateFrobenius S e]
    congr 1
    apply CommRingCat.hom_ext
    ext s
    exact hg s
  have _ : (f₁ ≫ f₂).smallEtaleBaseChange.EssSurj :=
    hcomp ▸ essSurj_smallEtaleBaseChange_iterateFrobenius (Spec (.of S)) p
      (Scheme.natCast_spec_eq_zero (CommRingCat.of S)) e
  exact essSurj_smallEtaleBaseChange_of_comp_left f₁ f₂

end FrobeniusInvariance

/-! ### 3. Pure Inseparability of the Fraction Field Extension -/

section PurelyInseparableFractionField

/-- For an integral injective extension of domains `R ↪ S`, every nonzero `t : S` divides a nonzero
element of `R` in `S`. -/
private lemma exists_nonzero_mul_eq_algebraMap_of_isIntegral
    {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [Algebra R S]
    (hint : (algebraMap R S).IsIntegral)
    {t : S} (ht : t ≠ 0) :
    ∃ (a : R) (u : S), a ≠ 0 ∧ algebraMap R S a = u * t := by
  classical
  have hex : ∃ d : ℕ, ∃ p : Polynomial R, p ≠ 0 ∧ p.natDegree = d ∧ Polynomial.aeval t p = 0 := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hint t
    exact ⟨p.natDegree, p, hp_monic.ne_zero, rfl, hp_eval⟩
  let d₀ := Nat.find hex
  obtain ⟨p, hp_ne, hp_deg, hp_eval⟩ := Nat.find_spec hex
  have ha0 : p.coeff 0 ≠ 0 := by
    intro h0
    have hdiv : Polynomial.X * p.divX = p := by
      have h := Polynomial.X_mul_divX_add p
      rw [h0, map_zero, add_zero] at h
      exact h
    have hq_ne : p.divX ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hdiv
      exact hp_ne hdiv.symm
    have hq_eval : Polynomial.aeval t p.divX = 0 := by
      have h1 : t * Polynomial.aeval t p.divX = 0 := by
        have := congrArg (Polynomial.aeval t) hdiv
        simp only [map_mul, Polynomial.aeval_X, hp_eval] at this
        exact this
      exact (mul_eq_zero.mp h1).resolve_left ht
    have hdeg_p : p.natDegree = p.divX.natDegree + 1 := by
      conv_lhs => rw [← hdiv]
      exact Polynomial.natDegree_X_mul hq_ne
    have hq_deg : p.divX.natDegree < d₀ := by
      rw [show d₀ = Nat.find hex from rfl, ← hp_deg, hdeg_p]
      exact Nat.lt_succ_self _
    exact Nat.find_min hex hq_deg ⟨p.divX, hq_ne, rfl, hq_eval⟩
  have hsplit := congrArg (Polynomial.aeval t) (Polynomial.X_mul_divX_add p)
  simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hp_eval] at hsplit
  refine ⟨p.coeff 0, -(Polynomial.aeval t p.divX), ha0, ?_⟩
  have h1 : algebraMap R S (p.coeff 0) = -(t * Polynomial.aeval t p.divX) :=
    eq_neg_of_add_eq_zero_right hsplit
  rw [h1, neg_mul, mul_comm]

/-- For an injective affine universal homeomorphism `R ↪ S` between domains, the induced extension
`FractionRing R →+* FractionRing S` is purely inseparable. -/
theorem isPurelyInseparable_fractionRing_of_uh
    {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S))
    (huh : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    let φKE : FractionRing R →+* FractionRing S :=
      IsLocalization.map (T := nonZeroDivisors S) (FractionRing S) (algebraMap R S) (fun _ hr ↦
        mem_nonZeroDivisors_of_ne_zero fun h ↦
          nonZeroDivisors.ne_zero hr (hinj (h.trans (map_zero _).symm)))
    let _ : Algebra (FractionRing R) (FractionRing S) := φKE.toAlgebra
    IsPurelyInseparable (FractionRing R) (FractionRing S) := by
  intro φKE
  let _ : Algebra (FractionRing R) (FractionRing S) := φKE.toAlgebra
  have hRS_int : (algebraMap R S).IsIntegral :=
    ((IsUniversalHomeomorphism.SpecMap_iff _).mp huh).1
  have hcomm_RS : ∀ r : R, φKE (algebraMap R (FractionRing R) r) =
      algebraMap S (FractionRing S) (algebraMap R S r) := fun r ↦
    IsLocalization.map_eq _ r
  have _ : Algebra.IsIntegral (FractionRing R) (FractionRing S) := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨s, ⟨t, ht_mem⟩, rfl⟩ := IsLocalization.exists_mk'_eq (M := nonZeroDivisors S) x
    have ht_ne : t ≠ 0 := nonZeroDivisors.ne_zero ht_mem
    obtain ⟨a, u, ha_ne, hau⟩ :=
      exists_nonzero_mul_eq_algebraMap_of_isIntegral hRS_int ht_ne
    have hsu_int : _root_.IsIntegral (FractionRing R) (algebraMap S (FractionRing S) (s * u)) := by
      obtain ⟨p, hp_monic, hp_eval⟩ := hRS_int (s * u)
      refine ⟨p.map (algebraMap R (FractionRing R)), hp_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hmap : φKE.comp (algebraMap R (FractionRing R)) =
          (algebraMap S (FractionRing S)).comp (algebraMap R S) := by
        ext r; exact hcomm_RS r
      change Polynomial.eval₂ (φKE.comp (algebraMap R (FractionRing R)))
        (algebraMap S (FractionRing S) (s * u)) p = 0
      rw [hmap, ← Polynomial.hom_eval₂ (p := p) (f := algebraMap R S)
        (g := algebraMap S (FractionRing S)) (x := s * u), hp_eval, map_zero]
    have haK_ne : algebraMap R (FractionRing R) a ≠ 0 := by
      intro h0
      exact ha_ne (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))
    have hx_eq : IsLocalization.mk' (FractionRing S) s ⟨t, ht_mem⟩ =
        algebraMap (FractionRing R) (FractionRing S) (algebraMap R (FractionRing R) a)⁻¹ *
          algebraMap S (FractionRing S) (s * u) := by
      have htE_ne : algebraMap S (FractionRing S) t ≠ 0 := by
        intro h0
        exact ht_ne (IsFractionRing.injective S (FractionRing S) (h0.trans (map_zero _).symm))
      have haE_ne : algebraMap (FractionRing R) (FractionRing S)
          (algebraMap R (FractionRing R) a) ≠ 0 := by
        intro h0
        exact haK_ne ((RingHom.injective φKE) (h0.trans (map_zero _).symm))
      apply mul_right_cancel₀ htE_ne
      rw [IsLocalization.mk'_spec (M := nonZeroDivisors S)]
      have hprod : algebraMap S (FractionRing S) (s * u) * algebraMap S (FractionRing S) t =
          algebraMap S (FractionRing S) s *
            algebraMap (FractionRing R) (FractionRing S) (algebraMap R (FractionRing R) a) := by
        rw [map_mul, mul_assoc, ← map_mul, ← hau, ← hcomm_RS]
        rfl
      rw [mul_assoc, hprod, ← mul_assoc, mul_comm _ (algebraMap S (FractionRing S) s), mul_assoc,
        ← map_mul, inv_mul_cancel₀ haK_ne, map_one, mul_one]
    rw [hx_eq]
    exact (isIntegral_algebraMap).mul hsu_int
  let L : Type u := AlgebraicClosure (FractionRing S)
  have _ : Nonempty (FractionRing S →+* L) := ⟨algebraMap (FractionRing S) L⟩
  refine IsPurelyInseparable.of_injective_comp_algebraMap (F := FractionRing R)
    (E := FractionRing S) L fun g₁ g₂ hg ↦ ?_
  have hS_agree : CommRingCat.ofHom (algebraMap R S) ≫
        CommRingCat.ofHom (g₁.comp (algebraMap S (FractionRing S))) =
      CommRingCat.ofHom (algebraMap R S) ≫
        CommRingCat.ofHom (g₂.comp (algebraMap S (FractionRing S))) := by
    apply CommRingCat.hom_ext
    ext r
    change g₁ (algebraMap S (FractionRing S) (algebraMap R S r)) =
      g₂ (algebraMap S (FractionRing S) (algebraMap R S r))
    rw [← hcomm_RS r]
    exact RingHom.congr_fun hg (algebraMap R (FractionRing R) r)
  have hS_eq : CommRingCat.ofHom (g₁.comp (algebraMap S (FractionRing S))) =
      CommRingCat.ofHom (g₂.comp (algebraMap S (FractionRing S))) :=
    ((IsUniversalHomeomorphism.SpecMap_iff (CommRingCat.ofHom (algebraMap R S))).mp huh).2.1 L
      hS_agree
  exact IsLocalization.ringHom_ext (nonZeroDivisors S) (congrArg CommRingCat.Hom.hom hS_eq)

end PurelyInseparableFractionField

/-! ### 4. Birational Conductor Reduction and Noetherian Domain Case -/

section DomainCase

/-- Conductor ideal `{r : R | ∀ t : T, ∃ r' : R, algebraMap R T r' = algebraMap R T r * t}` of an
algebra `R → T`. -/
private def conductorIdeal (R T : Type u) [CommRing R] [CommRing T] [Algebra R T] : Ideal R where
  carrier := { r : R | ∀ t : T, ∃ r' : R, algebraMap R T r' = algebraMap R T r * t }
  add_mem' := fun ha hb t ↦ by
    obtain ⟨ra, hra⟩ := ha t
    obtain ⟨rb, hrb⟩ := hb t
    exact ⟨ra + rb, by rw [map_add, hra, hrb, map_add, add_mul]⟩
  zero_mem' := fun t ↦ ⟨0, by simp⟩
  smul_mem' := fun c x hx t ↦ by
    obtain ⟨rx, hrx⟩ := hx t
    exact ⟨c * rx, by rw [smul_eq_mul, map_mul, map_mul, hrx, mul_assoc]⟩

/-- `Ideal.map (algebraMap R T) (conductorIdeal R T)` has exact carrier
`algebraMap R T '' conductorIdeal R T`. -/
private lemma mem_map_conductorIdeal_iff
    {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] {t : T} :
    t ∈ Ideal.map (algebraMap R T) (conductorIdeal R T) ↔
      ∃ r ∈ conductorIdeal R T, algebraMap R T r = t := by
  let J : Ideal T := {
    carrier := algebraMap R T '' (conductorIdeal R T : Set R)
    add_mem' := by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a + b, Ideal.add_mem _ ha hb, map_add _ _ _⟩
    zero_mem' := ⟨0, Ideal.zero_mem _, map_zero _⟩
    smul_mem' := by
      rintro c _ ⟨r, hr, rfl⟩
      obtain ⟨r', hr'⟩ := hr c
      refine ⟨r', fun u ↦ ?_, by rw [smul_eq_mul, mul_comm, hr']⟩
      obtain ⟨r'', hr''⟩ := hr (c * u)
      exact ⟨r'', by rw [hr'', ← mul_assoc, ← hr']⟩
  }
  have hJ_eq : Ideal.map (algebraMap R T) (conductorIdeal R T) = J := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      exact ⟨r, hr, rfl⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact Ideal.mem_map_of_mem (algebraMap R T) hr
  rw [hJ_eq]
  rfl

/-- **Birational Noetherian domain case**: if `R ↪ T` is a finite injective universal homeomorphism
between Noetherian domains with a nonzero common denominator `d ∈ R`, and `smallEtaleBaseChange`
is essentially surjective over every nonzero quotient `R ⧸ I`, then it is essentially surjective for
`Spec T ⟶ Spec R`. -/
theorem essSurj_smallEtaleBaseChange_Spec_of_birational
    {R T : Type u} [CommRing R] [CommRing T] [IsNoetherianRing R]
    [Algebra R T] [Module.Finite R T]
    (hinj : Function.Injective (algebraMap R T))
    (huh : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R T))))
    (d : R) (hd_ne : d ≠ 0)
    (hd : ∀ t : T, ∃ r : R, algebraMap R T r = algebraMap R T d * t)
    (hIH : ∀ (I : Ideal R), I ≠ ⊥ → ∀ (S' : Type u) [CommRing S'] [Algebra (R ⧸ I) S']
      [Module.Finite (R ⧸ I) S']
      [IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) S')))],
      (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) S'))).smallEtaleBaseChange.EssSurj) :
    (Spec.map (CommRingCat.ofHom (algebraMap R T))).smallEtaleBaseChange.EssSurj := by
  let fRT : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let c : Ideal R := conductorIdeal R T
  have hc_ne : c ≠ ⊥ := fun hbot ↦ hd_ne (Ideal.mem_bot.mp (hbot ▸ hd))
  let J : Ideal T := Ideal.map (algebraMap R T) c
  let R₁ := R ⧸ c
  let R₀ := T ⧸ J
  let eR₀_tensor : R₀ ≃ₐ[R₁] (R₁ ⊗[R] T) :=
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor T c
  have _ : Module.Finite R₁ R₀ := by
    have _ : Module.Finite R₁ (R₁ ⊗[R] T) := inferInstance
    exact Module.Finite.equiv eR₀_tensor.symm.toLinearEquiv
  have huh₀ : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))) := by
    let p₁ : Spec (.of R₁) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R₁))
    let q₂ : Spec (.of R₀) ⟶ Spec (.of T) := Spec.map (CommRingCat.ofHom (algebraMap T R₀))
    let f₀ : Spec (.of R₀) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))
    let eRing : CommRingCat.of R₀ ≅ CommRingCat.of (T ⊗[R] R₁) :=
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot T c).toRingEquiv.toCommRingCatIso
    let ePB : pullback fRT p₁ ≅ Spec (.of R₀) :=
      pullbackSpecIso R T R₁ ≪≫ Scheme.Spec.mapIso eRing.op
    have hpb_fst : ePB.hom ≫ q₂ = pullback.fst fRT p₁ := by
      change (pullbackSpecIso R T R₁).hom ≫ Spec.map eRing.hom ≫ q₂ = pullback.fst fRT p₁
      rw [← Spec.map_comp]
      have hring :
          CommRingCat.ofHom (R := CommRingCat.of T) (S := CommRingCat.of (T ⊗[R] R₁))
            (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := T) (B := R₁)).toRingHom =
          CommRingCat.ofHom (algebraMap T R₀) ≫ eRing.hom := by
        apply CommRingCat.hom_ext
        ext t
        rfl
      rw [← hring]
      exact pullbackSpecIso_hom_fst R T R₁
    have hpb_snd : ePB.hom ≫ f₀ = pullback.snd fRT p₁ := by
      change (pullbackSpecIso R T R₁).hom ≫ Spec.map eRing.hom ≫ f₀ = pullback.snd fRT p₁
      rw [← Spec.map_comp]
      have hring :
          CommRingCat.ofHom (R := CommRingCat.of R₁) (S := CommRingCat.of (T ⊗[R] R₁))
            (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := R₁)).toRingHom =
          CommRingCat.ofHom (algebraMap R₁ R₀) ≫ eRing.hom := by
        apply CommRingCat.hom_ext
        ext x
        change (1 : T) ⊗ₜ[R] Ideal.Quotient.mk c x =
          (Algebra.TensorProduct.quotIdealMapEquivTensorQuot T c)
            (Ideal.Quotient.mk J (algebraMap R T x))
        rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rfl
      rw [← hring]
      exact pullbackSpecIso_hom_snd R T R₁
    have hpb : IsPullback q₂ f₀ fRT p₁ :=
      IsPullback.of_iso (IsPullback.of_hasPullback fRT p₁) ePB (Iso.refl _) (Iso.refl _)
        (Iso.refl _) (by simpa using hpb_fst.symm) (by simpa using hpb_snd.symm)
        (by simp) (by simp)
    exact MorphismProperty.of_isPullback hpb inferInstance
  -- Reduce to lifting affine étale `Spec C ⟶ Spec T` locally around each `w : Spec C`.
  refine essSurj_smallEtaleBaseChange_Spec_of_affine (CommRingCat.ofHom (algebraMap R T))
    fun C_cat p₀ hp₀ ↦ ?_
  obtain ⟨fC, rfl⟩ := Spec.map_surjective p₀
  let C : Type u := C_cat
  let _ : Algebra T C := fC.hom.toAlgebra
  have hC_et : Algebra.Etale T C :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hp₀)
  refine exists_smallEtaleBaseChange_iso_of_local_lifts fRT (Spec.map fC) fun w ↦ ?_
  -- Case split on whether the image of `w` in `Spec R` lies outside or inside `V(c)`.
  let t_pt : PrimeSpectrum T := (Spec.map fC) w
  let r_pt : PrimeSpectrum R := fRT t_pt
  by_cases hV : c ≤ r_pt.asIdeal
  · -- Case 2: `r_pt ∈ V(c)`. Use IH on `R₁ → R₀` and Ferrand patching along `c`.
    have hJ_le : J ≤ t_pt.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      exact hV
    let JC : Ideal C := Ideal.map (algebraMap T C) J
    have hJC_le : JC ≤ w.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      exact hJ_le
    let C₀ := C ⧸ JC
    let eC₀ : C₀ ≃ₐ[R₀] (R₀ ⊗[T] C) := Algebra.TensorProduct.quotIdealMapEquivQuotTensor C J
    have _ : Algebra.Etale R₀ C₀ := Algebra.Etale.of_equiv eC₀.symm
    let pC₀ : Spec (.of C₀) ⟶ Spec (.of R₀) := Spec.map (CommRingCat.ofHom (algebraMap R₀ C₀))
    have _ : Etale pC₀ :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
    have hEss₀ := hIH c hc_ne R₀
    let f₀ : Spec (.of R₀) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom (algebraMap R₁ R₀))
    let V₁ : (Spec (.of R₁)).Etale := f₀.smallEtaleBaseChange.objPreimage (Etale.mk pC₀)
    let eV₁ : f₀.smallEtaleBaseChange.obj V₁ ≅ Etale.mk pC₀ :=
      f₀.smallEtaleBaseChange.objObjPreimageIso (Etale.mk pC₀)
    have _ : Etale V₁.hom := V₁.prop
    -- Point `w₀ ∈ Spec C₀` corresponding to `w ∈ Spec C`, and its image `v₁ ∈ V₁`.
    let w_pt : PrimeSpectrum C := w
    let iC₀ : Spec (.of C₀) ⟶ Spec (.of C) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC))
    let w₀ : PrimeSpectrum C₀ := ⟨Ideal.map (Ideal.Quotient.mk JC) w_pt.asIdeal,
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]; exact hJC_le)⟩
    have hiC₀_w₀ : iC₀ w₀ = w := by
      apply PrimeSpectrum.ext
      change Ideal.comap (Ideal.Quotient.mk JC) (Ideal.map (Ideal.Quotient.mk JC) w_pt.asIdeal) =
        w_pt.asIdeal
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.mpr hJC_le]
    let eC₀_pb : Spec (.of C₀) ≅ pullback V₁.hom f₀ :=
      (Comma.leftIso ((Etale.forget _).mapIso eV₁.symm)) ≪≫
        Comma.leftIso (f₀.smallEtaleBaseChangeCompForgetIso.app V₁)
    have heC₀_pb_snd : eC₀_pb.hom ≫ pullback.snd V₁.hom f₀ = pC₀ := by
      have h1 : (Comma.leftIso (f₀.smallEtaleBaseChangeCompForgetIso.app V₁)).hom ≫
          pullback.snd V₁.hom f₀ =
          ((Etale.forget _).obj (f₀.smallEtaleBaseChange.obj V₁)).hom :=
        Over.w (f₀.smallEtaleBaseChangeCompForgetIso.app V₁).hom
      have h2 : (Comma.leftIso ((Etale.forget _).mapIso eV₁.symm)).hom ≫
          ((Etale.forget _).obj (f₀.smallEtaleBaseChange.obj V₁)).hom = pC₀ :=
        Over.w ((Etale.forget _).mapIso eV₁.symm).hom
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans h2)
    let q₁ : Spec (.of C₀) ⟶ V₁.left := eC₀_pb.hom ≫ pullback.fst V₁.hom f₀
    let v₁ : V₁.left := q₁ w₀
    obtain ⟨W₁, hW₁, hv₁, -⟩ := exists_isAffineOpen_mem_and_subset (x := v₁) (U := ⊤) trivial
    let A₁ : Type u := Γ(V₁.left, W₁)
    let pA₁ : Spec (.of A₁) ⟶ Spec (.of R₁) := hW₁.isoSpec.inv ≫ W₁.ι ≫ V₁.hom
    have _ : Etale pA₁ := inferInstance
    obtain ⟨fA₁, hfA₁⟩ := Spec.map_surjective pA₁
    let _ : Algebra R₁ A₁ := fA₁.hom.toAlgebra
    have hA₁_et : Algebra.Etale R₁ A₁ := by
      have : Etale (Spec.map fA₁) := hfA₁ ▸ inferInstance
      exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp this)
    -- Shrink `Spec C` to `D(h)` so that `Spec (C[1/h] ⧸ J)` lands inside `W₁ ×_{R₁} R₀`.
    have hw₀_in : w₀ ∈ (q₁ ⁻¹ᵁ W₁ : (Spec (.of C₀)).Opens) := hv₁
    obtain ⟨_, ⟨h₀, rfl⟩, hh₀_mem, hh₀_sub⟩ :=
      (PrimeSpectrum.isTopologicalBasis_basic_opens (R := C₀)).mem_nhds_iff.mp
        ((q₁ ⁻¹ᵁ W₁).isOpen.mem_nhds hw₀_in)
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective h₀
    let C' := Localization.Away h
    have hw_h : h ∉ w.asIdeal := by
      intro hh
      have hmem : Ideal.Quotient.mk JC h ∈ w₀.asIdeal := Ideal.mem_map_of_mem _ hh
      exact hh₀_mem hmem
    let J' : Ideal C' := Ideal.map (algebraMap T C') J
    let C'₀ := C' ⧸ J'
    let eC'₀_tens : C'₀ ≃ₐ[R₀] (R₀ ⊗[T] C') :=
      Algebra.TensorProduct.quotIdealMapEquivQuotTensor C' J
    have hh_eq : eC₀.symm ((1 : R₀) ⊗ₜ[T] h) = Ideal.Quotient.mk JC h := by
      apply eC₀.injective; rw [AlgEquiv.apply_symm_apply]; rfl
    let eC'₀_loc : C'₀ ≃ₐ[R₀] Localization.Away (Ideal.Quotient.mk JC h) :=
      eC'₀_tens.trans (hh_eq ▸ baseChangeLocalizationAwayAlgEquiv eC₀.symm h)
    -- Build the open immersion `j₀ : Spec C'₀ ⟶ Spec (R₀ ⊗[R₁] A₁)` over `Spec R₀`.
    have hW₁_eq : W₁.ι ≫ V₁.hom = hW₁.isoSpec.hom ≫ Spec.map fA₁ :=
      (Category.id_comp _).symm.trans
        ((congrArg (· ≫ (W₁.ι ≫ V₁.hom)) hW₁.isoSpec.hom_inv_id.symm).trans
          ((Category.assoc _ _ _).trans (congrArg (hW₁.isoSpec.hom ≫ ·) hfA₁.symm)))
    let pA : Spec (.of (R₀ ⊗[R₁] A₁)) ⟶ Spec (.of A₁) :=
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R₁) (A := R₀) (B := A₁)).toRingHom)
    let pR₀ : Spec (.of (R₀ ⊗[R₁] A₁)) ⟶ Spec (.of R₀) :=
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁) (A := R₀) (B := A₁)).toRingHom)
    let ePB_A : pullback (Spec.map fA₁) f₀ ≅ Spec (.of (R₀ ⊗[R₁] A₁)) :=
      pullbackSpecIso R₁ A₁ R₀ ≪≫
        Scheme.Spec.mapIso
          (Algebra.TensorProduct.comm R₁ A₁ R₀).toRingEquiv.toCommRingCatIso.symm.op
    have hePB_A_fst : ePB_A.hom ≫ pA = pullback.fst (Spec.map fA₁) f₀ := by
      dsimp only [ePB_A, pA, Iso.trans_hom, Functor.mapIso_hom]
      rw [Category.assoc]
      change (pullbackSpecIso R₁ A₁ R₀).hom ≫
        (Spec.map (Algebra.TensorProduct.comm R₁ A₁ R₀).toRingEquiv.toCommRingCatIso.symm.hom ≫
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := R₁) (A := R₀) (B := A₁)).toRingHom)) = _
      rw [← Spec.map_comp]
      have hinc :
          CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := R₁) (A := R₀) (B := A₁)).toRingHom
            ≫ (Algebra.TensorProduct.comm R₁ A₁ R₀).toRingEquiv.toCommRingCatIso.symm.hom =
          CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeft
              (R := R₁) (S := R₁) (A := A₁) (B := R₀)).toRingHom := by
        apply CommRingCat.hom_ext; ext a₁; rfl
      rw [hinc]
      exact pullbackSpecIso_hom_fst R₁ A₁ R₀
    have hePB_A_snd : ePB_A.hom ≫ pR₀ = pullback.snd (Spec.map fA₁) f₀ := by
      dsimp only [ePB_A, pR₀, Iso.trans_hom, Functor.mapIso_hom]
      rw [Category.assoc]
      change (pullbackSpecIso R₁ A₁ R₀).hom ≫
        (Spec.map (Algebra.TensorProduct.comm R₁ A₁ R₀).toRingEquiv.toCommRingCatIso.symm.hom ≫
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeft
              (R := R₁) (S := R₁) (A := R₀) (B := A₁)).toRingHom)) = _
      rw [← Spec.map_comp]
      have hinc :
          CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁) (A := R₀) (B := A₁)).toRingHom
            ≫ (Algebra.TensorProduct.comm R₁ A₁ R₀).toRingEquiv.toCommRingCatIso.symm.hom =
          CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := R₁) (A := A₁) (B := R₀)).toRingHom := by
        apply CommRingCat.hom_ext; ext r₀; rfl
      rw [hinc]
      exact pullbackSpecIso_hom_snd R₁ A₁ R₀
    let eW₁_pb : pullback (W₁.ι ≫ V₁.hom) f₀ ≅ Spec (.of (R₀ ⊗[R₁] A₁)) :=
      (pullback.congrHom hW₁_eq rfl) ≪≫
      (asIso (pullback.map (hW₁.isoSpec.hom ≫ Spec.map fA₁) f₀ (Spec.map fA₁) f₀
        hW₁.isoSpec.hom (𝟙 _) (𝟙 _) (by simp) (by simp))) ≪≫
      ePB_A
    let ιW₁_pb : pullback (W₁.ι ≫ V₁.hom) f₀ ⟶ pullback V₁.hom f₀ :=
      pullback.map (W₁.ι ≫ V₁.hom) f₀ V₁.hom f₀ W₁.ι (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hιW₁_pb_open : IsOpenImmersion ιW₁_pb := by
      have hpb_W₁ : IsPullback (pullback.fst (W₁.ι ≫ V₁.hom) f₀) ιW₁_pb W₁.ι
          (pullback.fst V₁.hom f₀) :=
        IsPullback.of_bot (by
          simpa [ιW₁_pb] using IsPullback.of_hasPullback (W₁.ι ≫ V₁.hom) f₀)
          (by simp [ιW₁_pb]) (IsPullback.of_hasPullback V₁.hom f₀)
      exact MorphismProperty.of_isPullback hpb_W₁ inferInstance
    let eLoc_iso : Spec (.of C'₀) ≅ Spec (.of (Localization.Away (Ideal.Quotient.mk JC h))) :=
      Scheme.Spec.mapIso eC'₀_loc.toRingEquiv.toCommRingCatIso.symm.op
    let i_loc : Spec (.of C'₀) ⟶ Spec (.of C₀) :=
      eLoc_iso.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap C₀ (Localization.Away (Ideal.Quotient.mk JC h))))
    have hi_loc_open : IsOpenImmersion i_loc := inferInstance
    have hi_loc_range : Set.range (i_loc ≫ eC₀_pb.hom).base ⊆ Set.range ιW₁_pb.base := by
      rintro _ ⟨z, rfl⟩
      have hzC₀ : (i_loc z : PrimeSpectrum C₀) ∈
          (PrimeSpectrum.basicOpen (Ideal.Quotient.mk JC h) : Set (PrimeSpectrum C₀)) := by
        rw [← PrimeSpectrum.localization_away_comap_range
          (Localization.Away (Ideal.Quotient.mk JC h)) (Ideal.Quotient.mk JC h)]
        exact ⟨eLoc_iso.hom z, rfl⟩
      have hzW₁ : q₁ (i_loc z) ∈ W₁ := hh₀_sub hzC₀
      have hrange_eq : Set.range ιW₁_pb.base =
          (pullback.fst V₁.hom f₀).base ⁻¹' Set.range W₁.ι.base := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨pullback.fst (W₁.ι ≫ V₁.hom) f₀ x, by
            change W₁.ι (pullback.fst (W₁.ι ≫ V₁.hom) f₀ x) = pullback.fst V₁.hom f₀ (ιW₁_pb x)
            rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst]⟩
        · intro hy
          have hmem : y ∈ (pullback.fst V₁.hom f₀) ⁻¹ᵁ W₁ := by
            simpa [Scheme.Opens.range_ι] using hy
          let jU : ((pullback.fst V₁.hom f₀) ⁻¹ᵁ W₁).toScheme ⟶ pullback (W₁.ι ≫ V₁.hom) f₀ :=
            pullback.lift ((pullback.fst V₁.hom f₀).resLE W₁ _ le_rfl)
              (((pullback.fst V₁.hom f₀) ⁻¹ᵁ W₁).ι ≫ pullback.snd V₁.hom f₀) (by
                rw [Category.assoc, Scheme.Hom.resLE_comp_ι_assoc, pullback.condition])
          refine ⟨jU ⟨y, hmem⟩, ?_⟩
          have hjU_comp : jU ≫ ιW₁_pb = ((pullback.fst V₁.hom f₀) ⁻¹ᵁ W₁).ι := by
            ext
            · simp [jU, ιW₁_pb, Scheme.Hom.resLE_comp_ι]
            · simp [jU, ιW₁_pb]
          change (jU ≫ ιW₁_pb) ⟨y, hmem⟩ = y
          rw [hjU_comp]
          rfl
      rw [hrange_eq]
      simpa [Scheme.Opens.range_ι, q₁] using hzW₁
    let j₀_raw : Spec (.of C'₀) ⟶ pullback (W₁.ι ≫ V₁.hom) f₀ :=
      IsOpenImmersion.lift ιW₁_pb (i_loc ≫ eC₀_pb.hom) hi_loc_range
    have hj₀_raw_comp : j₀_raw ≫ ιW₁_pb = i_loc ≫ eC₀_pb.hom :=
      IsOpenImmersion.lift_fac ιW₁_pb (i_loc ≫ eC₀_pb.hom) hi_loc_range
    have hj₀_raw_open : IsOpenImmersion j₀_raw := by
      have _ : Etale (j₀_raw ≫ ιW₁_pb) := hj₀_raw_comp ▸ inferInstance
      have _ : Etale j₀_raw := Etale.of_comp j₀_raw ιW₁_pb
      have _ : UniversallyInjective (j₀_raw ≫ ιW₁_pb) := hj₀_raw_comp ▸ inferInstance
      have _ : UniversallyInjective j₀_raw := universallyInjective_of_comp j₀_raw ιW₁_pb
      exact IsOpenImmersion.of_etale_of_universallyInjective j₀_raw
    let j₀ : Spec (.of C'₀) ⟶ Spec (.of (R₀ ⊗[R₁] A₁)) := j₀_raw ≫ eW₁_pb.hom
    have hj₀_open : IsOpenImmersion j₀ := inferInstance
    obtain ⟨φ₀_cat, hφ₀⟩ := Spec.map_surjective j₀
    -- Check `j₀` lies over `Spec R₀`, so `φ₀_cat.hom` is an `R₀`-algebra map.
    have hj₀_snd : j₀ ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁) (A := R₀) (B := A₁)).toRingHom) =
        Spec.map (CommRingCat.ofHom (algebraMap R₀ C'₀)) := by
      have hW₁_snd : eW₁_pb.hom ≫ pR₀ = pullback.snd (W₁.ι ≫ V₁.hom) f₀ := by
        calc eW₁_pb.hom ≫ pR₀
            = (pullback.congrHom hW₁_eq rfl).hom ≫
                pullback.map (hW₁.isoSpec.hom ≫ Spec.map fA₁) f₀ (Spec.map fA₁) f₀
                  hW₁.isoSpec.hom (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
                (ePB_A.hom ≫ pR₀) := by
              simp only [eW₁_pb, Iso.trans_hom, asIso_hom, Category.assoc]
          _ = (pullback.congrHom hW₁_eq rfl).hom ≫
                pullback.map (hW₁.isoSpec.hom ≫ Spec.map fA₁) f₀ (Spec.map fA₁) f₀
                  hW₁.isoSpec.hom (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
                pullback.snd (Spec.map fA₁) f₀ :=
              congrArg _ (congrArg _ hePB_A_snd)
          _ = pullback.snd (W₁.ι ≫ V₁.hom) f₀ := by simp
      have hι_snd : ιW₁_pb ≫ pullback.snd V₁.hom f₀ = pullback.snd (W₁.ι ≫ V₁.hom) f₀ := by
        simp [ιW₁_pb]
      rw [show j₀ = j₀_raw ≫ eW₁_pb.hom from rfl, Category.assoc, hW₁_snd, ← hι_snd,
        ← Category.assoc, hj₀_raw_comp, Category.assoc, heC₀_pb_snd]
      change Spec.map eC'₀_loc.toRingEquiv.toCommRingCatIso.symm.hom ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap C₀ (Localization.Away (Ideal.Quotient.mk JC h)))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R₀ C₀)) = _
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      ext r₀
      change eC'₀_loc.symm (algebraMap C₀ (Localization.Away (Ideal.Quotient.mk JC h))
        (algebraMap R₀ C₀ r₀)) = algebraMap R₀ C'₀ r₀
      rw [← IsScalarTower.algebraMap_apply R₀ C₀ (Localization.Away (Ideal.Quotient.mk JC h)),
        AlgEquiv.commutes]
    -- Find `w'₀ : Spec C'₀` mapping to `w₀`, and pick `g₁ ∈ A₁` with `D(1 ⊗ g₁) ⊆ j₀.opensRange`.
    have hw₀_in_loc : w₀ ∈ Set.range i_loc.base := by
      have hw₀_b : w₀ ∈ (PrimeSpectrum.basicOpen (Ideal.Quotient.mk JC h) : Set _) := hh₀_mem
      rw [← PrimeSpectrum.localization_away_comap_range
        (Localization.Away (Ideal.Quotient.mk JC h)) (Ideal.Quotient.mk JC h)] at hw₀_b
      obtain ⟨z₀, hz₀⟩ := hw₀_b
      let z₀_pt : Spec (.of (Localization.Away (Ideal.Quotient.mk JC h))) := z₀
      refine ⟨eLoc_iso.inv z₀_pt, ?_⟩
      have h1 : i_loc (eLoc_iso.inv z₀_pt) =
          Spec.map (CommRingCat.ofHom (algebraMap C₀ (Localization.Away (Ideal.Quotient.mk JC h))))
            ((eLoc_iso.inv ≫ eLoc_iso.hom) z₀_pt) := rfl
      rw [h1, Iso.inv_hom_id]
      exact hz₀
    obtain ⟨w'₀, hw'₀⟩ := hw₀_in_loc
    have hpA_homeo : IsHomeomorph pA.base := by
      have hpb_A : IsPullback pA pR₀ (Spec.map fA₁) f₀ :=
        IsPullback.of_iso (IsPullback.of_hasPullback (Spec.map fA₁) f₀) ePB_A
          (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simpa using hePB_A_fst.symm) (by simpa using hePB_A_snd.symm)
          (by simp) (by simp)
      have _ : IsUniversalHomeomorphism pA := MorphismProperty.of_isPullback hpb_A.flip huh₀
      exact IsUniversalHomeomorphism.isHomeomorph pA
    have hU_open : IsOpen (pA.base '' Set.range j₀.base) :=
      hpA_homeo.isOpenMap _ j₀.isOpenEmbedding.isOpen_range
    have hv_in : pA (j₀ w'₀) ∈ pA.base '' Set.range j₀.base := ⟨j₀ w'₀, ⟨w'₀, rfl⟩, rfl⟩
    obtain ⟨_, ⟨g₁, rfl⟩, hg₁_mem, hg₁_sub⟩ :=
      (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A₁)).mem_nhds_iff.mp
        (hU_open.mem_nhds hv_in)
    have hD_sub :
        (PrimeSpectrum.basicOpen ((1 : R₀) ⊗ₜ[R₁] g₁) : Set (PrimeSpectrum (R₀ ⊗[R₁] A₁))) ⊆
          Set.range j₀.base := by
      intro x hx
      have hpx : pA x ∈ (PrimeSpectrum.basicOpen g₁ : Set (PrimeSpectrum A₁)) := hx
      obtain ⟨y, hy_range, hy_eq⟩ := hg₁_sub hpx
      exact hpA_homeo.injective hy_eq ▸ hy_range
    -- Apply `algEquiv_localizationAway_of_isOpenImmersion` to `φ₀`.
    let _ : Algebra (R₀ ⊗[R₁] A₁) C'₀ := φ₀_cat.hom.toAlgebra
    have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (R₀ ⊗[R₁] A₁) C'₀))) :=
      hφ₀.symm ▸ hj₀_open
    obtain ⟨eLoc⟩ := algEquiv_localizationAway_of_isOpenImmersion
      (A := R₀ ⊗[R₁] A₁) (B := C'₀) ((1 : R₀) ⊗ₜ[R₁] g₁) (hφ₀.symm ▸ hD_sub)
    let _ : IsScalarTower R₀ (R₀ ⊗[R₁] A₁) C'₀ := IsScalarTower.of_algebraMap_eq fun r₀ ↦ by
      have hring : CommRingCat.ofHom (algebraMap R₀ C'₀) =
          CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁) (A := R₀) (B := A₁)).toRingHom
            ≫ φ₀_cat := by
        apply Quiver.Hom.op_inj
        apply Scheme.Spec.map_injective
        change Spec.map (CommRingCat.ofHom (algebraMap R₀ C'₀)) =
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁) (A := R₀) (B := A₁)).toRingHom
            ≫ φ₀_cat)
        rw [Spec.map_comp, hφ₀]
        exact hj₀_snd.symm
      exact ConcreteCategory.congr_hom hring r₀
    let f₀_bar : C'₀ := φ₀_cat.hom ((1 : R₀) ⊗ₜ[R₁] g₁)
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective f₀_bar
    -- Patch `B₁ := Localization.Away g₁` and `B₂ := Localization.Away f` via `ferrandPatchEtale`.
    let B₁ := Localization.Away g₁
    let B₂ := Localization.Away f
    have _ : Algebra.Etale R₁ B₁ := algebra_etale_localizationAway g₁
    have _ : Algebra.Etale T C' := algebra_etale_localizationAway h
    have _ : Algebra.Etale T B₂ := algebra_etale_localizationAway f
    let eR₀B₁ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] Localization.Away ((1 : R₀) ⊗ₜ[R₁] g₁) :=
      baseChangeLocalizationAwayAlgEquiv (.refl) g₁
    let eR₀B₂ : (R₀ ⊗[T] B₂) ≃ₐ[R₀] Localization.Away f₀_bar := by
      have hf_eq : eC'₀_tens.symm (1 ⊗ₜ[T] f) = f₀_bar := by
        rw [← hf]
        apply eC'₀_tens.injective
        rw [AlgEquiv.apply_symm_apply]
        rfl
      exact hf_eq ▸ baseChangeLocalizationAwayAlgEquiv eC'₀_tens.symm f
    let eLocR₀ : Localization.Away ((1 : R₀) ⊗ₜ[R₁] g₁) ≃ₐ[R₀] Localization.Away f₀_bar :=
      { eLoc.toRingEquiv with
        commutes' := fun r₀ ↦ by
          change eLoc (algebraMap (R₀ ⊗[R₁] A₁) _ (algebraMap R₀ (R₀ ⊗[R₁] A₁) r₀)) = _
          rw [eLoc.commutes]
          exact (IsScalarTower.algebraMap_apply
            R₀ (R₀ ⊗[R₁] A₁) (Localization.Away f₀_bar) r₀).symm }
    let θ : (R₀ ⊗[R₁] B₁) ≃ₐ[R₀] (R₀ ⊗[T] B₂) := (eR₀B₁.trans eLocR₀).trans eR₀B₂.symm
    have _ : IsScalarTower R R₁ R₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hpb_cond : ∀ (r₁ : R₁) (t : T), algebraMap R₁ R₀ r₁ = algebraMap T R₀ t →
        ∃ r : R, algebraMap R R₁ r = r₁ ∧ algebraMap R T r = t := by
      intro r₁ t hrt
      obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r₁
      have hdiff : algebraMap R T r' - t ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        exact sub_eq_zero.mpr (by
          have : algebraMap R R₀ r' = algebraMap R₁ R₀ (Ideal.Quotient.mk c r') :=
            IsScalarTower.algebraMap_apply R R₁ R₀ r'
          rw [← this] at hrt
          exact hrt)
      obtain ⟨x, hx_c, hx_eq⟩ := mem_map_conductorIdeal_iff.mp hdiff
      refine ⟨r' - x, ?_, ?_⟩
      · change Ideal.Quotient.mk c (r' - x) = Ideal.Quotient.mk c r'
        rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hx_c, sub_zero]
      · rw [map_sub, hx_eq, sub_sub_cancel]
    obtain ⟨B, _, _, hB_et, _, e₂, _⟩ := ferrandPatchEtale
      (R := R) (R₁ := R₁) (R₂ := T) (R₀ := R₀)
      Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
      (fun r _ h2 ↦ hinj (h2.trans (map_zero _).symm)) hpb_cond θ
    let jB₂ : Spec (.of B₂) ⟶ Spec (.of C) :=
      Spec.map (CommRingCat.ofHom (algebraMap C' B₂)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap C C'))
    have hjB₂_open : IsOpenImmersion jB₂ := inferInstance
    have hjB₂_w : jB₂ ≫ Spec.map fC = Spec.map (CommRingCat.ofHom (algebraMap T B₂)) := by
      dsimp only [jB₂]
      rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      rfl
    have hw_in_B₂ : w ∈ jB₂.opensRange := by
      have hw_C' : w ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap C C'))).base := by
        change w ∈ Set.range (PrimeSpectrum.comap (algebraMap C C'))
        rw [PrimeSpectrum.localization_away_comap_range C' h]
        exact hw_h
      obtain ⟨w', hw'⟩ := hw_C'
      have hf_not_mem : f ∉ w'.asIdeal := by
        have hf₀_not_mem : f₀_bar ∉ w'₀.asIdeal := by
          have hmem : (1 : R₀) ⊗ₜ[R₁] g₁ ∉ (j₀ w'₀).asIdeal := hg₁_mem
          change (1 : R₀) ⊗ₜ[R₁] g₁ ∉ (Spec.map φ₀_cat w'₀).asIdeal
          rwa [hφ₀]
        have hiC'₀_w'₀ : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J')) w'₀ = w' := by
          apply (Spec.map (CommRingCat.ofHom (algebraMap C C'))).isOpenEmbedding.injective
          have hsq : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J')) ≫
              Spec.map (CommRingCat.ofHom (algebraMap C C')) = i_loc ≫ iC₀ := by
            change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J')) ≫
                Spec.map (CommRingCat.ofHom (algebraMap C C')) =
              Spec.map eC'₀_loc.toRingEquiv.toCommRingCatIso.symm.hom ≫
                Spec.map (CommRingCat.ofHom
                  (algebraMap C₀ (Localization.Away (Ideal.Quotient.mk JC h)))) ≫
                Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk JC))
            rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
            congr 1
            apply CommRingCat.hom_ext
            ext x
            change Ideal.Quotient.mk J' (algebraMap C C' x) =
              eC'₀_loc.symm (algebraMap C₀ (Localization.Away (Ideal.Quotient.mk JC h))
                (Ideal.Quotient.mk JC x))
            apply eC'₀_loc.injective
            rw [AlgEquiv.apply_symm_apply]
            change (hh_eq ▸ baseChangeLocalizationAwayAlgEquiv eC₀.symm h)
              ((1 : R₀) ⊗ₜ[T] algebraMap C C' x) = _
            have hbase :=
              baseChangeLocalizationAwayAlgEquiv_apply_tmul eC₀.symm h x (1 : R₀)
            have hbase' : ∀ (y : C₀) (hy : eC₀.symm ((1 : R₀) ⊗ₜ[T] h) = y),
                (hy ▸ baseChangeLocalizationAwayAlgEquiv eC₀.symm h)
                  ((1 : R₀) ⊗ₜ[T] algebraMap C C' x) =
                  algebraMap C₀ (Localization.Away y) (eC₀.symm ((1 : R₀) ⊗ₜ[T] x)) := by
              rintro _ rfl; exact hbase
            rw [hbase' _ hh_eq]
            congr 1
            apply eC₀.injective
            rw [AlgEquiv.apply_symm_apply]
            rfl
          rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply, hw'₀, hiC₀_w₀, hw']
        intro hfw'
        rw [← hiC'₀_w'₀] at hfw'
        exact hf₀_not_mem (hf ▸ hfw')
      have hw'_B₂ : w' ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap C' B₂))).base := by
        change w' ∈ Set.range (PrimeSpectrum.comap (algebraMap C' B₂))
        rw [PrimeSpectrum.localization_away_comap_range B₂ f]
        exact hf_not_mem
      obtain ⟨w'', hw''⟩ := hw'_B₂
      refine ⟨w'', ?_⟩
      change (Spec.map (CommRingCat.ofHom (algebraMap C C')))
        ((Spec.map (CommRingCat.ofHom (algebraMap C' B₂))) w'') = w
      rw [hw'', hw']
    exact local_lift_of_openImmersion_algEquiv (Spec.map fC) jB₂ hjB₂_w e₂ w hw_in_B₂
  · -- Case 1: `r_pt ∉ V(c)`. Pick `a ∈ c` with `a ∉ r_pt.asIdeal`; then `R[1/a] ≃ T[1/a]`.
    obtain ⟨a, ha_c, ha_not_mem⟩ := IsConcreteLE.not_le_iff_exists.mp hV
    let aT : T := algebraMap R T a
    let aC : C := algebraMap T C aT
    have haC_not_mem : aC ∉ w.asIdeal := ha_not_mem
    let Ra := Localization.Away a
    let Ta := Localization.Away aT
    let Ca := Localization.Away aC
    -- `Ra → Ta` is an `R`-algebra isomorphism because `a ∈ c`.
    let φRT : Ra →ₐ[R] Ta :=
      IsLocalization.Away.liftAlgHom a (f := Algebra.ofId R Ta) (by
        change IsUnit (algebraMap R Ta a)
        rw [IsScalarTower.algebraMap_apply R T Ta]
        exact IsLocalization.Away.algebraMap_isUnit aT)
    have hφRT_bij : Function.Bijective φRT := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        obtain ⟨rx, ⟨sx, nx, hnx⟩, rfl⟩ := IsLocalization.exists_mk'_eq (M := Submonoid.powers a) x
        obtain ⟨ry, ⟨sy, ny, hny⟩, rfl⟩ := IsLocalization.exists_mk'_eq (M := Submonoid.powers a) y
        have hmk : ∀ (r : R) (s : Submonoid.powers a) (n : ℕ), a ^ n = s.1 →
            φRT (IsLocalization.mk' (M := Submonoid.powers a) Ra r s) =
              IsLocalization.mk' (M := Submonoid.powers aT) Ta (algebraMap R T r)
                ⟨aT ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers aT) n⟩ := fun r s n hs ↦ by
          symm
          apply (IsLocalization.mk'_eq_iff_eq_mul (S := Ta)).mpr
          have hpow : algebraMap T Ta (aT ^ n) = φRT (algebraMap R Ra s.1) := by
            rw [← hs, φRT.commutes, IsScalarTower.algebraMap_apply R T Ta,
              map_pow (algebraMap R T)]
          rw [hpow, ← map_mul, IsLocalization.mk'_spec (M := Submonoid.powers a) Ra r s,
            φRT.commutes, IsScalarTower.algebraMap_apply R T Ta]
        rw [hmk rx _ nx hnx, hmk ry _ ny hny, IsLocalization.eq] at hxy
        obtain ⟨⟨_, k, rfl⟩, hk⟩ := hxy
        dsimp only at hk
        have hreq : a ^ k * (sy * rx) = a ^ k * (sx * ry) := hinj (by
          rw [← hnx, ← hny]
          simpa only [map_mul, map_pow, aT] using hk)
        exact IsLocalization.eq.mpr
          ⟨⟨a ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers a) k⟩, hreq⟩
      · intro y
        obtain ⟨t, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (M := Submonoid.powers aT) y
        obtain ⟨r, hr⟩ := ha_c t
        let s : Submonoid.powers a :=
          ⟨a ^ (n + 1), Submonoid.pow_mem _ (Submonoid.mem_powers a) (n + 1)⟩
        refine ⟨IsLocalization.mk' (M := Submonoid.powers a) Ra r s, ?_⟩
        symm
        apply (IsLocalization.mk'_eq_iff_eq_mul (S := Ta)).mpr
        have h1 : φRT (IsLocalization.mk' (M := Submonoid.powers a) Ra r s) *
            algebraMap T Ta (aT ^ n * aT) = algebraMap T Ta (algebraMap R T r) := by
          have hpow : algebraMap T Ta (aT ^ n * aT) = φRT (algebraMap R Ra (a ^ (n + 1))) := by
            simp only [φRT.commutes, IsScalarTower.algebraMap_apply R T Ta, pow_succ, map_mul,
              map_pow, aT]
          rw [hpow, ← map_mul, IsLocalization.mk'_spec (M := Submonoid.powers a) Ra r s,
            φRT.commutes, IsScalarTower.algebraMap_apply R T Ta]
        have haT_unit : IsUnit (algebraMap T Ta aT) := IsLocalization.Away.algebraMap_isUnit aT
        apply haT_unit.mul_right_cancel
        change algebraMap T Ta t * algebraMap T Ta aT =
          φRT (IsLocalization.mk' (M := Submonoid.powers a) Ra r s) *
            algebraMap T Ta (aT ^ n) * algebraMap T Ta aT
        rw [mul_assoc, ← map_mul (algebraMap T Ta) (aT ^ n) aT, h1, hr, map_mul]
        change algebraMap T Ta t * algebraMap T Ta aT = algebraMap T Ta aT * algebraMap T Ta t
        rw [mul_comm]
    let eRT : Ra ≃ₐ[R] Ta := AlgEquiv.ofBijective φRT hφRT_bij
    -- Equip `Ca` with the `Ra`-algebra structure via `eRT`, making `Ca` étale over `R` and
    -- `T ⊗[R] Ca ≃ₐ[T] Ca`.
    let _ : Algebra R Ca := ((algebraMap T Ca).comp (algebraMap R T)).toAlgebra
    have _ : IsScalarTower R T Ca := IsScalarTower.of_algebraMap_eq' rfl
    let φTaCa : Ta →ₐ[T] Ca :=
      IsLocalization.Away.liftAlgHom aT (f := Algebra.ofId T Ca) (by
        change IsUnit (algebraMap T Ca aT)
        rw [IsScalarTower.algebraMap_apply T C Ca]
        exact IsLocalization.Away.algebraMap_isUnit aC)
    let _ : Algebra Ta Ca := φTaCa.toRingHom.toAlgebra
    have _ : IsScalarTower T Ta Ca := IsScalarTower.of_algebraMap_eq fun t ↦ by
      change algebraMap T Ca t = φTaCa (algebraMap T Ta t)
      exact (φTaCa.commutes t).symm
    let _ : Algebra Ra Ca := ((algebraMap Ta Ca).comp eRT.toRingHom).toAlgebra
    have _ : IsScalarTower R Ra Ca := IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap T Ca (algebraMap R T r) = algebraMap Ta Ca (eRT (algebraMap R Ra r))
      rw [eRT.commutes, IsScalarTower.algebraMap_apply R T Ta,
        ← IsScalarTower.algebraMap_apply T Ta Ca]
    have _ : Algebra.Etale T Ca := algebra_etale_localizationAway aC
    have hTa_Ca : Etale (Spec.map (CommRingCat.ofHom (algebraMap Ta Ca))) := by
      have hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap T Ta))) :=
        Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of T) aT
      have hT_Ca : Etale (Spec.map (CommRingCat.ofHom (algebraMap T Ca))) :=
        (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
      have hcomp : Spec.map (CommRingCat.ofHom (algebraMap Ta Ca)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap T Ta)) =
          Spec.map (CommRingCat.ofHom (algebraMap T Ca)) := by
        rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext
        ext t; exact (IsScalarTower.algebraMap_apply T Ta Ca t).symm
      have _ : Etale (Spec.map (CommRingCat.ofHom (algebraMap Ta Ca)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap T Ta))) := hcomp ▸ hT_Ca
      exact Etale.of_comp (Spec.map (CommRingCat.ofHom (algebraMap Ta Ca)))
        (Spec.map (CommRingCat.ofHom (algebraMap T Ta)))
    have _ : Algebra.Etale Ra Ca := by
      have hcomp : Spec.map (CommRingCat.ofHom (algebraMap Ra Ca)) =
          Spec.map (CommRingCat.ofHom (algebraMap Ta Ca)) ≫
            (Scheme.Spec.mapIso eRT.toRingEquiv.toCommRingCatIso.op).hom := by
        change _ = Spec.map (CommRingCat.ofHom (algebraMap Ta Ca)) ≫
          Spec.map (CommRingCat.ofHom eRT.toRingHom)
        rw [← Spec.map_comp]; rfl
      have hRa_Ca : Etale (Spec.map (CommRingCat.ofHom (algebraMap Ra Ca))) := by
        rw [hcomp]; infer_instance
      exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hRa_Ca)
    have _ : Algebra.Etale R Ra := algebra_etale_localizationAway a
    have _ : Algebra.Etale R Ca := Algebra.Etale.comp R Ra Ca
    let eT_Ca : (T ⊗[R] Ca) ≃ₐ[T] Ca := by
      let φL : (T ⊗[R] Ca) →ₐ[T] Ca :=
        Algebra.TensorProduct.lift (Algebra.ofId T Ca)
          { (RingHom.id Ca) with
            commutes' := fun _ ↦ rfl }
          (fun _ _ ↦ mul_comm _ _)
      let ψL : Ca →ₐ[T] (T ⊗[R] Ca) := {
        (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := Ca)).toRingHom with
        commutes' := fun t ↦ by
          change (1 : T) ⊗ₜ[R] algebraMap T Ca t = t ⊗ₜ[R] (1 : Ca)
          obtain ⟨r, hr⟩ := ha_c t
          have ha_inv_t : algebraMap R Ra a * eRT.symm (algebraMap T Ta t) = algebraMap R Ra r := by
            apply eRT.injective
            rw [map_mul, eRT.commutes, eRT.commutes, AlgEquiv.apply_symm_apply,
              IsScalarTower.algebraMap_apply R T Ta a, IsScalarTower.algebraMap_apply R T Ta r,
              ← map_mul, ← hr]
          have hu : IsUnit (algebraMap R Ra a) := IsLocalization.Away.algebraMap_isUnit a
          obtain ⟨u, hu_eq⟩ := hu
          let aInv : Ra := (u⁻¹ : Raˣ)
          have ha_mul : algebraMap R Ra a * aInv = 1 := by
            rw [← hu_eq]; exact Units.mul_inv u
          have h_eq1 : (1 : T) ⊗ₜ[R] algebraMap T Ca t =
              (aT * t) ⊗ₜ[R] algebraMap Ra Ca aInv := by
            have h1 : algebraMap T Ca t =
                algebraMap R Ca r * algebraMap Ra Ca aInv := by
              have h2 : algebraMap Ra Ca (algebraMap R Ra a * eRT.symm (algebraMap T Ta t)) =
                  algebraMap Ra Ca (algebraMap R Ra r) := congrArg (algebraMap Ra Ca) ha_inv_t
              have h3 : algebraMap Ra Ca (eRT.symm (algebraMap T Ta t)) = algebraMap T Ca t := by
                change algebraMap Ta Ca (eRT (eRT.symm (algebraMap T Ta t))) = _
                rw [AlgEquiv.apply_symm_apply, ← IsScalarTower.algebraMap_apply T Ta Ca]
              rw [map_mul, h3] at h2
              calc algebraMap T Ca t
                  = algebraMap T Ca t * algebraMap Ra Ca 1 := by rw [map_one, mul_one]
                _ = algebraMap T Ca t * algebraMap Ra Ca (algebraMap R Ra a * aInv) := by
                      rw [ha_mul]
                _ = (algebraMap Ra Ca (algebraMap R Ra a) * algebraMap T Ca t) *
                      algebraMap Ra Ca aInv := by rw [map_mul]; ring
                _ = algebraMap R Ca r * algebraMap Ra Ca aInv := by
                      rw [h2, ← IsScalarTower.algebraMap_apply R Ra Ca]
            rw [h1, ← hr, ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
              Algebra.smul_def, mul_one]
          have h_eq2 : t ⊗ₜ[R] (1 : Ca) = (aT * t) ⊗ₜ[R] algebraMap Ra Ca aInv := by
            have h1 : (1 : Ca) = algebraMap R Ca a * algebraMap Ra Ca aInv := by
              rw [IsScalarTower.algebraMap_apply R Ra Ca, ← map_mul, ha_mul, map_one]
            rw [h1, ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
              Algebra.smul_def]
          rw [h_eq1, ← h_eq2]
      }
      refine AlgEquiv.ofAlgHom φL ψL ?_ ?_
      · apply AlgHom.ext; intro x
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        change algebraMap T Ca 1 * x = x
        rw [map_one, one_mul]
      · refine Algebra.TensorProduct.ext (by ext) ?_
        apply AlgHom.ext; intro x
        simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
          Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
        change (1 : T) ⊗ₜ[R] (algebraMap T Ca 1 * x) = (1 : T) ⊗ₜ[R] x
        rw [map_one, one_mul]
    let jCa : Spec (.of Ca) ⟶ Spec (.of C) :=
      Spec.map (CommRingCat.ofHom (algebraMap C Ca))
    have hjCa_open : IsOpenImmersion jCa :=
      Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of C) aC
    have hjCa_w : jCa ≫ Spec.map fC = Spec.map (CommRingCat.ofHom (algebraMap T Ca)) := by
      dsimp only [jCa]; rw [← Spec.map_comp]; rfl
    have hw_Ca : w ∈ jCa.opensRange := by
      change w ∈ Set.range (PrimeSpectrum.comap (algebraMap C Ca))
      rw [PrimeSpectrum.localization_away_comap_range Ca aC]
      exact haC_not_mem
    exact local_lift_of_openImmersion_algEquiv (Spec.map fC) jCa hjCa_w eT_Ca w hw_Ca

/-- **Noetherian domain case**: if `R ↪ S` is a finite injective universal homeomorphism between
Noetherian domains and `smallEtaleBaseChange` is essentially surjective over every nonzero quotient
`R ⧸ I`, then `(Spec.map (algebraMap R S)).smallEtaleBaseChange.EssSurj` holds. -/
theorem essSurj_smallEtaleBaseChange_Spec_of_domain
    {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing R]
    [IsDomain R] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S))
    (huh : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (hIH : ∀ (I : Ideal R), I ≠ ⊥ → ∀ (S' : Type u) [CommRing S'] [Algebra (R ⧸ I) S']
      [Module.Finite (R ⧸ I) S']
      [IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) S')))],
      (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) S'))).smallEtaleBaseChange.EssSurj) :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).smallEtaleBaseChange.EssSurj := by
  classical
  let K := FractionRing R
  let E := FractionRing S
  let φKE : K →+* E :=
    IsLocalization.map (T := nonZeroDivisors S) E (algebraMap R S) (fun _ hr ↦
      mem_nonZeroDivisors_of_ne_zero fun h ↦
        nonZeroDivisors.ne_zero hr (hinj (h.trans (map_zero _).symm)))
  let _ : Algebra K E := φKE.toAlgebra
  have hpi : IsPurelyInseparable K E := isPurelyInseparable_fractionRing_of_uh hinj huh
  have hcomm_RS : ∀ r : R, φKE (algebraMap R K r) = algebraMap S E (algebraMap R S r) := fun r ↦
    IsLocalization.map_eq _ r
  obtain ⟨G, hG_span⟩ := (Module.Finite.fg_top (R := R) (M := S))
  -- Helper: from a finite `R`-generating set `H` of a subalgebra `T ⊆ S` whose elements map into
  -- `range φKE`, produce a nonzero common denominator `d ∈ R`.
  have mk_denom : ∀ (T : Subalgebra R S) [Module.Finite R T],
      (∀ t : T, algebraMap S E t.1 ∈ Set.range φKE) →
      ∃ d : R, d ≠ 0 ∧ ∀ t : T, ∃ r : R, algebraMap R T r = algebraMap R T d * t := by
    intro T _ hrange
    obtain ⟨H, hH_span⟩ := (Module.Finite.fg_top (R := R) (M := T))
    have hgen : ∀ h : H, ∃ (r d : R), d ≠ 0 ∧ algebraMap R T r = algebraMap R T d * h.1 := by
      intro h
      obtain ⟨k, hk⟩ := hrange h.1
      obtain ⟨r, ⟨d, hd_mem⟩, rfl⟩ := IsLocalization.exists_mk'_eq (M := nonZeroDivisors R) k
      have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
      refine ⟨r, d, hd_ne, Subtype.ext ?_⟩
      apply IsFractionRing.injective S E
      simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
      rw [map_mul, ← hcomm_RS r, ← hcomm_RS d]
      change φKE (algebraMap R K r) = φKE (algebraMap R K d) * algebraMap S E h.1.1
      rw [← hk, ← map_mul]
      congr 1
      exact (IsLocalization.mk'_spec' K r ⟨d, hd_mem⟩).symm
    choose r_h d_h hd_ne_h h_eq using hgen
    let d : R := ∏ h : H, d_h h
    have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ ↦ hd_ne_h h
    refine ⟨d, hd_ne, fun t ↦ ?_⟩
    have ht_mem : t ∈ Submodule.span R (H : Set T) := hH_span.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun x _ ↦
        ∃ r : R, algebraMap R T r = algebraMap R T d * x) ?_ ?_ ?_ ?_ ht_mem
    · intro x hx
      let h : H := ⟨x, hx⟩
      let d_other : R := ∏ h' ∈ Finset.univ.erase h, d_h h'
      have hd_split : d = d_other * d_h h := by
        dsimp only [d, d_other]
        rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ h)]
      refine ⟨d_other * r_h h, ?_⟩
      rw [map_mul, h_eq h, hd_split, map_mul, mul_assoc]
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨rx, hrx⟩ ⟨ry, hry⟩
      exact ⟨rx + ry, by rw [map_add, hrx, hry, mul_add]⟩
    · rintro c x _ ⟨rx, hrx⟩
      refine ⟨c * rx, ?_⟩
      rw [map_mul, hrx, Algebra.smul_def, mul_left_comm]
  have charP_of_inj : ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B),
      Function.Injective φ → ∀ (q : ℕ) [CharP A q], CharP B q := fun φ h q _ ↦
    ⟨fun n ↦ by rw [← map_natCast φ, ← map_zero φ, h.eq_iff, CharP.cast_eq_zero_iff _ q]⟩
  -- Split on the characteristic of `R`.
  have _ : CharP R (ringChar R) := ringChar.charP R
  rcases CharP.char_is_prime_or_zero R (ringChar R) with hp_prime | hp_zero
  · -- Prime characteristic `p`: factor `R ↪ T ↪ S` where `T = R[g^{p^e} : g ∈ G]`.
    let p := ringChar R
    have _ : Fact p.Prime := ⟨hp_prime⟩
    have _ : CharP R p := ringChar.charP R
    have _ : CharP S p := charP_of_inj (algebraMap R S) hinj p
    have _ : CharP K p := charP_of_inj (algebraMap R K) (IsFractionRing.injective R K) p
    have _ : ExpChar K p := ExpChar.prime hp_prime
    have hpow_g : ∀ g : G, ∃ n : ℕ, (algebraMap S E g.1) ^ (p ^ n) ∈ Set.range φKE := fun g ↦
      IsPurelyInseparable.pow_mem K p (algebraMap S E g.1)
    choose n_g hn_g using hpow_g
    let e : ℕ := Finset.univ.sup n_g
    have hpow_ge : ∀ g : G, (algebraMap S E g.1) ^ (p ^ e) ∈ Set.range φKE := by
      intro g
      obtain ⟨k, hk⟩ := hn_g g
      have hle : n_g g ≤ e := Finset.le_sup (Finset.mem_univ g)
      refine ⟨k ^ (p ^ (e - n_g g)), ?_⟩
      rw [map_pow, hk, ← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
    let T_sub : Subalgebra R S := Algebra.adjoin R ((fun g : S ↦ g ^ (p ^ e)) '' (G : Set S))
    let T : Type u := T_sub
    have _ : IsDomain T := inferInstance
    have _ : Module.Finite R T :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian T_sub.toSubmodule)
    have hT_range : ∀ t : T, algebraMap S E t.1 ∈ Set.range φKE := by
      intro t
      let A_rng : Subalgebra R S := {
        carrier := { s : S | algebraMap S E s ∈ Set.range φKE }
        mul_mem' := by
          rintro x y ⟨kx, hkx⟩ ⟨ky, hky⟩
          exact ⟨kx * ky, by rw [map_mul, hkx, hky, map_mul]⟩
        one_mem' := ⟨1, by rw [map_one, map_one]⟩
        add_mem' := by
          rintro x y ⟨kx, hkx⟩ ⟨ky, hky⟩
          exact ⟨kx + ky, by rw [map_add, hkx, hky, map_add]⟩
        zero_mem' := ⟨0, by rw [map_zero, map_zero]⟩
        algebraMap_mem' := fun r ↦ ⟨algebraMap R K r, hcomm_RS r⟩
      }
      have hle : T_sub ≤ A_rng := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨g, hg, rfl⟩
        change algebraMap S E (g ^ (p ^ e)) ∈ Set.range φKE
        rw [map_pow]
        exact hpow_ge ⟨g, hg⟩
      exact hle t.2
    obtain ⟨d, hd_ne, hd⟩ := mk_denom T_sub hT_range
    have hinj_RT : Function.Injective (algebraMap R T) := fun x y hxy ↦
      hinj (congrArg Subtype.val hxy)
    have huh_RT : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap R T))) := by
      let φ₁ : CommRingCat.of R ⟶ CommRingCat.of T := CommRingCat.ofHom (algebraMap R T)
      let ι : CommRingCat.of T ⟶ CommRingCat.of S := CommRingCat.ofHom T_sub.val.toRingHom
      have hcomp : Spec.map ι ≫ Spec.map φ₁ =
          Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
        rw [← Spec.map_comp]; rfl
      have hRS_int : (algebraMap R S).IsIntegral :=
        ((IsUniversalHomeomorphism.SpecMap_iff _).mp huh).1
      have hι_int : ι.hom.IsIntegral := fun s ↦ by
        obtain ⟨q, hq_m, hq_e⟩ := hRS_int s
        exact ⟨q.map (algebraMap R T), hq_m.map _, by rw [Polynomial.eval₂_map]; exact hq_e⟩
      have _ : Surjective (Spec.map ι) := by
        rw [surjective_iff, funext (Spec.map_apply ι)]
        exact RingHom.IsIntegral.comap_surjective hι_int Subtype.val_injective
      have _ : UniversallyInjective (Spec.map ι ≫ Spec.map φ₁) := hcomp ▸ inferInstance
      have _ : Surjective (Spec.map ι ≫ Spec.map φ₁) := hcomp ▸ inferInstance
      have hφ₁_uinj : UniversallyInjective (Spec.map φ₁) :=
        UniversallyInjective.of_comp_surjective (Spec.map ι) (Spec.map φ₁)
      have hφ₁_surj : Surjective (Spec.map φ₁) := by
        rw [surjective_iff]
        exact Function.Surjective.of_comp (g := (Spec.map ι).base)
          ((surjective_iff (Spec.map ι ≫ Spec.map φ₁)).mp inferInstance)
      have hφ₁_int : IsIntegralHom (Spec.map φ₁) := by
        rw [IsIntegralHom.SpecMap_iff]
        exact (Algebra.IsIntegral.of_finite R T).isIntegral
      exact (isUniversalHomeomorphism_iff_isIntegralHom_universallyInjective_surjective _).mpr
        ⟨hφ₁_int, hφ₁_uinj, hφ₁_surj⟩
    have _ : (Spec.map (CommRingCat.ofHom (algebraMap R T))).smallEtaleBaseChange.EssSurj :=
      essSurj_smallEtaleBaseChange_Spec_of_birational hinj_RT huh_RT d hd_ne hd hIH
    have _ : CharP T p := charP_of_inj (algebraMap R T) hinj_RT p
    have hpow_TS : ∀ s : S, s ^ (p ^ e) ∈ Set.range (algebraMap T S) := by
      intro s
      have hs_mem : s ∈ Submodule.span R (G : Set S) := hG_span.symm ▸ Submodule.mem_top
      have hmem_T : s ^ (p ^ e) ∈ T_sub := by
        refine Submodule.span_induction (p := fun x _ ↦ x ^ (p ^ e) ∈ T_sub) ?_ ?_ ?_ ?_ hs_mem
        · intro g hg
          exact Algebra.subset_adjoin ⟨g, hg, rfl⟩
        · rw [zero_pow (pow_ne_zero e hp_prime.ne_zero)]
          exact T_sub.zero_mem
        · intro x y _ _ hx hy
          rw [add_pow_char_pow]
          exact T_sub.add_mem hx hy
        · intro r x _ hx
          rw [Algebra.smul_def, mul_pow, ← map_pow]
          exact T_sub.mul_mem (T_sub.algebraMap_mem _) hx
      exact ⟨⟨s ^ (p ^ e), hmem_T⟩, rfl⟩
    have _ : (Spec.map (CommRingCat.ofHom (algebraMap T S))).smallEtaleBaseChange.EssSurj :=
      essSurj_smallEtaleBaseChange_Spec_of_pow_mem p e Subtype.val_injective hpow_TS
    have hcomp : Spec.map (CommRingCat.ofHom (algebraMap T S)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R T)) =
        Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
      rw [← Spec.map_comp]; rfl
    exact hcomp ▸ essSurj_smallEtaleBaseChange_comp
      (Spec.map (CommRingCat.ofHom (algebraMap T S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R T)))
  · -- Characteristic zero: `K → E` is surjective, so `R ↪ S` is directly birational.
    have _ : CharP R 0 := hp_zero ▸ ringChar.charP R
    have _ : CharZero R := CharP.charP_to_charZero R
    have _ : CharP K 0 := charP_of_inj (algebraMap R K) (IsFractionRing.injective R K) 0
    have _ : CharZero K := CharP.charP_to_charZero K
    have hsurj_KE : Function.Surjective φKE :=
      IsPurelyInseparable.surjective_algebraMap_of_isSeparable K E
    have _ : Module.Finite R (⊤ : Subalgebra R S) :=
      Module.Finite.equiv (Subalgebra.topEquiv (R := R) (A := S)).symm.toLinearEquiv
    obtain ⟨d, hd_ne, hd_top⟩ := mk_denom (⊤ : Subalgebra R S) fun s ↦ hsurj_KE (algebraMap S E s.1)
    have hd : ∀ s : S, ∃ r : R, algebraMap R S r = algebraMap R S d * s := fun s ↦ by
      obtain ⟨r, hr⟩ := hd_top ⟨s, trivial⟩
      exact ⟨r, congrArg Subtype.val hr⟩
    exact essSurj_smallEtaleBaseChange_Spec_of_birational hinj huh d hd_ne hd hIH

end DomainCase

end AlgebraicGeometry.Scheme.Hom
