/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.EtaleDim.StrictHenselPush
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
public import PaperLib.RingTheory.Henselian.StrictHenselization.Transitivity
public import TauCeti.RingTheory.StrictHenselization.Field

import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClosedSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing
import TauCeti.RingTheory.StrictHenselization.ResidueField
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.CohomologicalDimension

/-!
# Higher Direct Image Vanishing and Stalks of Generic-Point Pushforwards

Following M. Artin, A. Grothendieck, and J.-L. Verdier (*Théorie des topos et cohomologie étale des
schémas (SGA 4), Tome 3*, Lecture Notes in Math. 305, Springer, 1973, Exp. IX–X) and J. S. Milne
(*Étale Cohomology*, Princeton Univ. Press, 1980, Ch. II–III), this module establishes under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Higher Direct Image Vanishing**:
   Hilbert 90 stalk vanishing `R^1 j_* 𝔾_{m, Spec K} = 0` (`isZero_r1_genericPush_gm`), torsion
   vanishing `R^q j_* F = 0` for `q ≥ 2` on any locally DVR domain `R` with `ℓ` invertible
   (`isZero_genericHigherDirectImage_of_torsion`, `isZero_genericHigherDirectImage_mu`,
   `isZero_genericHigherDirectImage_tateTwist`), and `q ≥ 1` vanishing on any integral domain `R`
   whose local strict Henselizations are domains containing `R` with fraction fields of
   `ℓ`-cohomological dimension `0` (`isZero_genericHigherDirectImage_of_cd_zero`).
2. **Stalks of `𝔾_m`, `j_* 𝔾_m`, and `j_* μ_n`**:
   canonical strict-Henselian stalk identifications `(𝔾_m)_Ω ≃+ (R^{sh})ˣ` and
   `(j_* 𝔾_{m,K})_Ω ≃+ (Frac R^{sh})ˣ` (`exists_gm_and_genericPushGm_stalkEquivs`), monomorphicity
   `Mono (gmToGenericPushGm R K)`, and isomorphism `IsIso (muToGenericPushMu R K n)`.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointVanishing

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Scheme TauCeti TauCeti.StrictHenselization Limits
open scoped TensorProduct
open PaperLib.NumberTheory.Iwasawa.DedekindEtalePic
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
open PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois
open PaperLib.NumberTheory.Iwasawa.EtaleDim.StrictHenselPush
open PaperLib.StrictHenselization

universe u

/-! ### Section 1: Geometric Points of `Spec R` and Higher Direct Image Vanishing -/

/-- Residue field `κ(x)` of a point `x ∈ Spec R`. -/
abbrev ptKappa (R : Type u) [CommRing R] (x : PrimeSpectrum R) : Type u :=
  IsLocalRing.ResidueField (Localization.AtPrime x.asIdeal)

/-- Separable closure `κ(x)^s` of the residue field at `x ∈ Spec R`. -/
abbrev ptSepClos (R : Type u) [CommRing R] (x : PrimeSpectrum R) : Type u :=
  SeparableClosure (ptKappa R x)

/-- Scalar tower `R → R_x → κ(x)^s`. -/
lemma isScalarTower_ptSepClos (R : Type u) [CommRing R] (x : PrimeSpectrum R) :
    IsScalarTower R (Localization.AtPrime x.asIdeal) (ptSepClos R x) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ Subtype.ext <|
    IsScalarTower.algebraMap_apply R (Localization.AtPrime x.asIdeal)
      (AlgebraicClosure (ptKappa R x)) r

/-- The canonical map `R_x → κ(x)^s` is a local ring homomorphism. -/
lemma isLocalHom_ptSepClos (R : Type u) [CommRing R] (x : PrimeSpectrum R) :
    IsLocalHom (algebraMap (Localization.AtPrime x.asIdeal) (ptSepClos R x)) :=
  ⟨fun a ha ↦ by
    by_contra hna
    exact ha.ne_zero (by
      rw [IsScalarTower.algebraMap_apply (Localization.AtPrime x.asIdeal) (ptKappa R x)
        (ptSepClos R x)]
      change algebraMap (ptKappa R x) (ptSepClos R x) (IsLocalRing.residue _ a) = 0
      rw [(IsLocalRing.residue_eq_zero_iff a).mpr ((IsLocalRing.mem_maximalIdeal a).mpr hna),
        map_zero])⟩

/-- Conservativity criterion: a sheaf `F` on `(Spec R)_ét` is zero if all geometric stalks
`F_{κ(x)^s}` are subsingletons. -/
lemma isZero_of_forall_ptGeomHom {R : Type u} [CommRing R] {F : EtSh R}
    (h : ∀ x : PrimeSpectrum R,
      Subsingleton (((shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})).obj F)) :
    Limits.IsZero F := by
  have hcov : ⋃ x : PrimeSpectrum R,
      Set.range (specHom (algebraMap R (ptSepClos R x))) = .univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    have _ : x.asIdeal.IsPrime := x.isPrime
    have _ := isScalarTower_ptSepClos R x
    refine ⟨x, ⟨⊥, Ideal.isPrime_bot⟩,
      PrimeSpectrum.ext (le_antisymm (fun r hr ↦ ?_) (fun r hr ↦ ?_))⟩
    · change algebraMap R (ptSepClos R x) r = 0 at hr
      rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime x.asIdeal) (ptSepClos R x),
        IsScalarTower.algebraMap_apply (Localization.AtPrime x.asIdeal) (ptKappa R x)
          (ptSepClos R x)] at hr
      change (algebraMap (ptKappa R x) (ptSepClos R x))
        (IsLocalRing.residue _ (algebraMap R (Localization.AtPrime x.asIdeal) r)) = 0 at hr
      have hmem := (IsLocalRing.residue_eq_zero_iff _).mp
        ((algebraMap (ptKappa R x) (ptSepClos R x)).injective (hr.trans (map_zero _).symm))
      by_contra hnr
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
        (IsLocalization.map_units (Localization.AtPrime x.asIdeal)
          (⟨r, hnr⟩ : x.asIdeal.primeCompl)))
    · change algebraMap R (ptSepClos R x) r = 0
      rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime x.asIdeal) (ptSepClos R x),
        IsScalarTower.algebraMap_apply (Localization.AtPrime x.asIdeal) (ptKappa R x)
          (ptSepClos R x)]
      change (algebraMap (ptKappa R x) (ptSepClos R x))
        (IsLocalRing.residue _ (algebraMap R (Localization.AtPrime x.asIdeal) r)) = 0
      rw [(IsLocalRing.residue_eq_zero_iff _).mpr
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ x.asIdeal r).mpr hr), map_zero]
  have h0 : IsIso (0 : F ⟶ F) := by
    have : ∀ Φ : (ObjectProperty.ofObj fun x : PrimeSpectrum R ↦
        (specScheme R).pointSmallEtale (specHom (algebraMap R (ptSepClos R x)))).FullSubcategory,
        IsIso (Φ.obj.sheafFiber.map (0 : F ⟶ F)) := fun ⟨_, ⟨x⟩⟩ ↦ by
      have _ := h x; rw [Functor.map_zero]
      exact isIso_of_bijective_addCommGrp _
        ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    exact ((Scheme.isConservative_pointSmallEtale
      (fun x : PrimeSpectrum R ↦ specHom (algebraMap R (ptSepClos R x)))
      hcov).jointlyReflectIsomorphisms AddCommGrpCat.{u}).isIso (0 : F ⟶ F)
  exact (Limits.IsZero.iff_id_eq_zero F).mpr (by
    rw [← Category.id_comp (0 : F ⟶ F), ← IsIso.hom_inv_id (0 : F ⟶ F),
      Limits.zero_comp, Limits.comp_zero])

/-- Strict Henselization at the generic point `⊥` is isomorphic to `κ(⊥)^s`. -/
@[expose] def shRingEquivPtSepClosOfBot {R : Type u} [CommRing R] [IsDomain R]
    (x : PrimeSpectrum R) (hx0 : x.asIdeal = ⊥) : shRing R (ptSepClos R x) ≃+* ptSepClos R x := by
  have _ := isScalarTower_ptSepClos R x; have _ := isLocalHom_ptSepClos R x
  have hbp : x.asIdeal.primeCompl = nonZeroDivisors R := by
    ext r; simp only [Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
      SetLike.mem_coe, hx0, Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
  have _ : IsFractionRing R (Localization.AtPrime x.asIdeal) := by
    rw [IsFractionRing, ← hbp]; infer_instance
  have hinj : Function.Injective
      (toTarget (Localization.AtPrime x.asIdeal) (ptSepClos R x)).toRingHom := by
    let _ : Field (Localization.AtPrime x.asIdeal) :=
      IsFractionRing.toField (A := R) (K := Localization.AtPrime x.asIdeal)
    exact toTarget_injective_of_field (Localization.AtPrime x.asIdeal) (ptSepClos R x)
  exact (localizationRingEquiv R (ptSepClos R x) x.asIdeal.primeCompl
    (Localization.AtPrime x.asIdeal)).trans (RingEquiv.ofBijective
    (toTarget (Localization.AtPrime x.asIdeal) (ptSepClos R x)).toRingHom
    ⟨hinj, toTarget_surjective _ _⟩)

/-- If a domain is ring-isomorphic to a field, the map to its fraction field is bijective. -/
lemma algebraMap_bijective_of_ringEquiv_field {A Ω : Type u} [CommRing A] [IsDomain A]
    [Field Ω] (e : A ≃+* Ω) : Function.Bijective (algebraMap A (FractionRing A)) :=
  ⟨IsFractionRing.injective A _, fun z ↦ by
    obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hd0 : e d ≠ 0 :=
      fun h0 ↦ nonZeroDivisors.ne_zero hd (e.injective (h0.trans (map_zero e).symm))
    refine ⟨e.symm (e a * (e d)⁻¹), ?_⟩
    have hm : e.symm (e a * (e d)⁻¹) * d = a := e.injective (by
      rw [map_mul, e.apply_symm_apply, mul_assoc, inv_mul_cancel₀ hd0, mul_one])
    rw [eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr
      (nonZeroDivisors.ne_zero hd)), ← map_mul, hm]⟩

private lemma isZero_genericHigherDirectImage_of_localH (R K : Type u) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (hsh : ∀ x : PrimeSpectrum R,
      IsDomain (shRing R (ptSepClos R x)) ∧
        Function.Injective (algebraMap R (shRing R (ptSepClos R x))))
    (F : EtSh K) (m : ℕ)
    (h : ∀ (x : PrimeSpectrum R)
      (_ : IsScalarTower R (Localization.AtPrime x.asIdeal) (ptSepClos R x))
      (_ : IsLocalHom (algebraMap (Localization.AtPrime x.asIdeal) (ptSepClos R x)))
      [IsDomain (shRing R (ptSepClos R x))]
      (hRV : Function.Injective (algebraMap R (shRing R (ptSepClos R x)))),
      let _ := shFracAlgebra R (ptSepClos R x) K hRV
      Subsingleton (continuousCohomology (m + 1)
        (TopRep.res (shLocalGaloisSubgroup R (ptSepClos R x) K hRV).subtype
          (fieldStalkTopRep K F)))) :
    Limits.IsZero ((genericHigherDirectImage R K (m + 1)).obj F) := by
  refine isZero_of_forall_ptGeomHom fun x ↦ ?_
  have hs := isScalarTower_ptSepClos R x; have hl := isLocalHom_ptSepClos R x
  obtain ⟨hDom, hRV⟩ := hsh x
  let _ : IsDomain (shRing R (ptSepClos R x)) := hDom
  have _ := subsingleton_stalk_higherDirectImage_galoisSheaf R (ptSepClos R x) K hRV
    (fieldStalkTopRep K F)
    (ofDiscreteModule_isSmoothDiscrete (R := ℤ) (G := AbsoluteGaloisGroup K) _) m (h x hs hl hRV)
  let eSh := ((shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})).mapIso
    ((genericHigherDirectImage R K (m + 1)).mapIso (sheafIsoGaloisSheaf K F))
  exact (AddEquiv.ofBijective eSh.hom.hom
    (ConcreteCategory.bijective_of_isIso eSh.hom)).injective.subsingleton

/-- **Hilbert 90 stalk vanishing**: `R^1 j_* 𝔾_{m, Spec K} = 0` for any locally DVR domain `R`. -/
theorem isZero_r1_genericPush_gm (R K : Type u) [CommRing R] [IsDomain R] [IsLocallyDVR R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    Limits.IsZero ((genericHigherDirectImage R K 1).obj (gmEtaleSheaf (specScheme K))) := by
  refine isZero_genericHigherDirectImage_of_localH R K
    (fun x ↦
      have _ := isScalarTower_ptSepClos R x; have _ := isLocalHom_ptSepClos R x
      isDomain_and_injective_shRing_atPrime R x.asIdeal (ptSepClos R x))
    (gmEtaleSheaf (specScheme K)) 0 fun x _ _ _ hRV ↦ ?_
  let _ := shFracAlgebra R (ptSepClos R x) K hRV
  let H := shLocalGaloisSubgroup R (ptSepClos R x) K hRV
  have hHcl : IsClosed (H : Set (AbsoluteGaloisGroup K)) :=
    InfiniteGalois.fixingSubgroup_isClosed (shFracEmb R (ptSepClos R x) K hRV).fieldRange
  obtain ⟨hbijGm, heGm⟩ := bijective_and_smul_gmFieldStalkEval K
  let eGm : FieldEtaleStalk K (gmEtaleSheaf (specScheme K)) ≃+ UnitsCoeff K :=
    AddEquiv.ofBijective (gmFieldStalkEval K).hom hbijGm
  let Y₁ := fieldStalkTopRep K (gmEtaleSheaf (specScheme K))
  let Y₂ := ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K)
  have _ : DiscreteTopology (TopRep.res H.subtype Y₁) :=
    inferInstanceAs (DiscreteTopology (FieldEtaleStalk K _))
  have _ : DiscreteTopology (TopRep.res H.subtype Y₂) :=
    inferInstanceAs (DiscreteTopology (UnitsCoeff K))
  let eRep : TopRep.res H.subtype Y₁ ≅ TopRep.res H.subtype Y₂ :=
    { hom := { hom' := { toContinuousLinearMap := ⟨eGm.toAddMonoidHom.toIntLinearMap,
                           continuous_of_discreteTopology⟩
                         isIntertwining' := fun h ↦ ContinuousLinearMap.ext fun v ↦ heGm h.1 v } }
      inv := { hom' := { toContinuousLinearMap := ⟨eGm.symm.toAddMonoidHom.toIntLinearMap,
                           continuous_of_discreteTopology⟩
                         isIntertwining' := fun h ↦ ContinuousLinearMap.ext fun (v : UnitsCoeff K) ↦
                           eGm.injective (by
                             change eGm (eGm.symm (h.1 • v)) = eGm (h.1 • eGm.symm v)
                             rw [eGm.apply_symm_apply]
                             exact ((heGm h.1 (eGm.symm v)).trans
                               (congrArg (h.1 • ·) (eGm.apply_symm_apply v))).symm) } }
      hom_inv_id := by ext v; exact eGm.symm_apply_apply v
      inv_hom_id := by ext v; exact eGm.apply_symm_apply v }
  have _ : Subsingleton (ContCohomology.H1 H (UnitsCoeff K)) :=
    subsingleton_H1_unitsCoeff_of_isClosed K H hHcl
  have _ : Subsingleton (continuousCohomology 1 (TopRep.res H.subtype Y₂)) :=
    (ContCohomology.explicitH1AddEquivContinuousCohomology H
      (UnitsCoeff K)).symm.injective.subsingleton
  exact TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_iso eRep 1

/-- **Higher direct image vanishing `R^q j_* F = 0` (`q ≥ 2`)** for any `ℓ`-primary torsion sheaf
`F` on `Spec K` and any locally DVR domain `R` in which `ℓ` is invertible. -/
theorem isZero_genericHigherDirectImage_of_torsion (R K : Type u) [CommRing R] [IsDomain R]
    [IsLocallyDVR R] [Field K] [Algebra R K] [IsFractionRing R K]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : R)) (F : EtSh K)
    (htors : ∀ m : FieldEtaleStalk K F, ∃ k : ℕ, (ℓ ^ k) • m = 0)
    (q : ℕ) (hq : 2 ≤ q) :
    Limits.IsZero ((genericHigherDirectImage R K q).obj F) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  refine isZero_genericHigherDirectImage_of_localH R K
    (fun x ↦
      have _ := isScalarTower_ptSepClos R x; have _ := isLocalHom_ptSepClos R x
      isDomain_and_injective_shRing_atPrime R x.asIdeal (ptSepClos R x))
    F m fun x _ _ _ hRV ↦ ?_
  let _ := shFracAlgebra R (ptSepClos R x) K hRV
  let H := shLocalGaloisSubgroup R (ptSepClos R x) K hRV
  have hcd : cohomologicalDimensionAt.{u} ℓ H ≤ 1 := by
    let eLoc := localizationRingEquiv R (ptSepClos R x) x.asIdeal.primeCompl
      (Localization.AtPrime x.asIdeal)
    let Lsh := FractionRing (shRing R (ptSepClos R x))
    let eH : AbsoluteGaloisGroup Lsh ≃ₜ* H :=
      absoluteGaloisGroupEquivFixingSubgroup K Lsh (shFracEmb R (ptSepClos R x) K hRV)
    rw [cohomologicalDimensionAt_congr eH.symm]
    by_cases hbot : x.asIdeal = ⊥
    · let eΩ := shRingEquivPtSepClosOfBot x hbot
      let eLΩ : Lsh ≃+* ptSepClos R x :=
        (RingEquiv.ofBijective _ (algebraMap_bijective_of_ringEquiv_field eΩ)).symm.trans eΩ
      have _ : IsSepClosed Lsh := IsSepClosed.of_ringEquiv eLΩ.symm
      have _ : Subsingleton (AbsoluteGaloisGroup Lsh) := ⟨fun σ τ ↦ AlgEquiv.ext fun z ↦ by
        obtain ⟨a, rfl⟩ := Algebra.mem_bot.mp
          (IsSeparable.mem_bot_of_isSepClosed (Algebra.IsSeparable.isSeparable Lsh z))
        rw [σ.commutes, τ.commutes]⟩
      let eBot : AbsoluteGaloisGroup Lsh ≃ₜ* (⊥ : Subgroup zHat.{u}) :=
        { toFun := fun _ ↦ 1, invFun := fun _ ↦ 1, left_inv := fun _ ↦ Subsingleton.elim _ _,
          right_inv := fun z ↦ Subtype.ext (Subgroup.mem_bot.mp z.2).symm,
          map_mul' := fun _ _ ↦ by simp, continuous_toFun := continuous_const,
          continuous_invFun := continuous_const }
      exact (cohomologicalDimensionAt_congr eBot).trans_le
        ((cohomologicalDimensionAt_le_of_isClosed isClosed_singleton).trans
          (zHat.cohomologicalDimensionAt_le_one (Fact.out : ℓ.Prime).ne_zero))
    · have _ : IsDiscreteValuationRing (Localization.AtPrime x.asIdeal) :=
        IsLocallyDVR.isDiscreteValuationRing_atPrime x.asIdeal hbot
      let Vloc := shRing (Localization.AtPrime x.asIdeal) (ptSepClos R x)
      have _ : IsDiscreteValuationRing Vloc := inferInstance
      have _ : HenselianLocalRing Vloc := inferInstance
      have _ : IsSepClosed (IsLocalRing.ResidueField Vloc) := inferInstance
      have hℓV : IsUnit (ℓ : Vloc) := by
        simpa only [map_natCast] using
          (hℓ.map (algebraMap R (Localization.AtPrime x.asIdeal))).map (algebraMap _ Vloc)
      let eFrac : Lsh ≃+* FractionRing Vloc := IsLocalization.ringEquivOfRingEquiv
        (S := Lsh) (Q := FractionRing Vloc) eLoc (by
          ext r; constructor
          · rintro ⟨a, ha, rfl⟩
            exact mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
              mem_nonZeroDivisors_iff_ne_zero.mp ha (eLoc.injective (h0.trans (map_zero eLoc).symm))
          · intro hr
            refine ⟨eLoc.symm r, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
              mem_nonZeroDivisors_iff_ne_zero.mp hr
                (by rw [← eLoc.apply_symm_apply r, h0, map_zero]), eLoc.apply_symm_apply r⟩)
      let _ : Algebra K (FractionRing Vloc) :=
        (eFrac.toRingHom.comp
          (@algebraMap K Lsh _ _ (shFracAlgebra R (ptSepClos R x) K hRV))).toAlgebra
      let emb' : FractionRing Vloc →ₐ[K] SeparableClosure K :=
        { toRingHom := (shFracEmb R (ptSepClos R x) K hRV).toRingHom.comp eFrac.symm.toRingHom
          commutes' := fun k ↦ by
            change shFracEmb R (ptSepClos R x) K hRV (eFrac.symm (eFrac _)) = _
            rw [eFrac.symm_apply_apply]; exact (shFracEmb R (ptSepClos R x) K hRV).commutes k }
      have hfr : emb'.fieldRange = (shFracEmb R (ptSepClos R x) K hRV).fieldRange :=
        IntermediateField.ext fun z ↦ ⟨fun ⟨a, ha⟩ ↦ ⟨eFrac.symm a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨eFrac a, by
          change shFracEmb R (ptSepClos R x) K hRV (eFrac.symm (eFrac a)) = z
          rw [eFrac.symm_apply_apply]; exact ha⟩⟩
      let eSub : emb'.fieldRange.fixingSubgroup ≃ₜ* H :=
        { toFun := fun g ↦ ⟨g.1, (show emb'.fieldRange.fixingSubgroup = H from
            congrArg IntermediateField.fixingSubgroup hfr) ▸ g.2⟩
          invFun := fun g ↦ ⟨g.1, (show emb'.fieldRange.fixingSubgroup = H from
            congrArg IntermediateField.fixingSubgroup hfr).symm ▸ g.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
          map_mul' := fun _ _ ↦ Subtype.ext rfl
          continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
          continuous_invFun := continuous_induced_rng.mpr continuous_induced_dom }
      let eH' : AbsoluteGaloisGroup (FractionRing Vloc) ≃ₜ* H :=
        (absoluteGaloisGroupEquivFixingSubgroup K (FractionRing Vloc) emb').trans eSub
      rw [cohomologicalDimensionAt_congr (eH.trans eH'.symm)]
      exact cohomologicalDimensionAt_strictHenselDVR_frac_le_one Vloc (FractionRing Vloc) ℓ hℓV
  exact cohomologicalDimensionLE_iff.mp ((cohomologicalDimensionAt_le_iff ℓ H 1).mp hcd)
    (FieldEtaleStalk K F) htors (m + 1) (by omega)

/-- Higher direct image vanishing `R^q j_* F = 0` for all `q ≥ 1` on any integral domain `R` whose
local strict Henselizations are domains containing `R` with fraction fields of `ℓ`-cohomological
dimension `0`. -/
theorem isZero_genericHigherDirectImage_of_cd_zero (R K : Type u) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (ℓ : ℕ)
    (hsh : ∀ x : PrimeSpectrum R,
      IsDomain (shRing R (ptSepClos R x)) ∧
        Function.Injective (algebraMap R (shRing R (ptSepClos R x))))
    (hcd0 : ∀ x : PrimeSpectrum R,
      let _ : IsDomain (shRing R (ptSepClos R x)) := (hsh x).1
      cohomologicalDimensionAt.{u} ℓ
        (AbsoluteGaloisGroup (FractionRing (shRing R (ptSepClos R x)))) = 0)
    (F : EtSh K) (htors : ∀ m : FieldEtaleStalk K F, ∃ k : ℕ, (ℓ ^ k) • m = 0)
    (q : ℕ) (hq : 1 ≤ q) :
    Limits.IsZero ((genericHigherDirectImage R K q).obj F) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  refine isZero_genericHigherDirectImage_of_localH R K hsh F m fun x _ _ _ hRV ↦ ?_
  let _ := shFracAlgebra R (ptSepClos R x) K hRV
  let H := shLocalGaloisSubgroup R (ptSepClos R x) K hRV
  let eH : AbsoluteGaloisGroup (FractionRing (shRing R (ptSepClos R x))) ≃ₜ* H :=
    absoluteGaloisGroupEquivFixingSubgroup K _ (shFracEmb R (ptSepClos R x) K hRV)
  have hcd : cohomologicalDimensionAt.{u} ℓ H ≤ 0 := by
    rw [cohomologicalDimensionAt_congr eH.symm]; exact le_of_eq (hcd0 x)
  exact cohomologicalDimensionLE_iff.mp ((cohomologicalDimensionAt_le_iff ℓ H 0).mp hcd)
    (FieldEtaleStalk K F) htors (m + 1) (by omega)

/-- Vanishing `R^q j_* μ_{ℓ^m} = 0` for all `q ≥ 2` when `ℓ` is invertible in `R`. -/
theorem isZero_genericHigherDirectImage_mu (R K : Type u) [CommRing R] [IsDomain R]
    [IsLocallyDVR R] [Field K] [Algebra R K] [IsFractionRing R K]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : R)) (m q : ℕ) (hq : 2 ≤ q) :
    Limits.IsZero ((genericHigherDirectImage R K q).obj (muEtaleSheaf (specScheme K) (ℓ ^ m))) :=
  isZero_genericHigherDirectImage_of_torsion R K ℓ hℓ _ (fun z ↦ ⟨m, by
    obtain ⟨U, u, s, rfl⟩ := (fieldPoint K).toPresheafFiber_jointly_surjective
      (P := (muEtaleSheaf (specScheme K) (ℓ ^ m)).obj) z
    have hs : (ℓ ^ m) • s = 0 := Additive.toMul.injective (Subtype.ext
      ((mem_rootsOfUnity (ℓ ^ m) _).mp s.toMul.2))
    exact (map_nsmul ((fieldPoint K).toPresheafFiber U u
      (muEtaleSheaf (specScheme K) (ℓ ^ m)).obj).hom (ℓ ^ m) s).symm.trans
      ((congrArg _ hs).trans (map_zero _))⟩) q hq

/-- Underlying abelian-group étale sheaf of `tateTwistEtaleSheaf S n k`. -/
@[expose] def tateTwistAbEtaleSheaf (S : Scheme.{u}) (n k : ℕ) :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{u} where
  obj := (tateTwistEtaleSheaf S n k).obj ⋙
    forget₂ (ModuleCat.{u} (ZModULift.{u} n)) AddCommGrpCat.{u}
  property := by
    let F := tateTwistEtaleSheaf S n k; let R0 := ZModULift.{u} n
    refine Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u}) ?_
    refine (isSheaf_iff_isSheaf_of_type _ _).mpr ?_
    let e : F.obj ⋙ coyoneda.obj (op (ModuleCat.of R0 R0)) ≅
        (F.obj ⋙ forget₂ (ModuleCat.{u} R0) AddCommGrpCat.{u}) ⋙
          CategoryTheory.forget AddCommGrpCat.{u} :=
      NatIso.ofComponents (fun U ↦ Equiv.toIso
        { toFun := fun φ ↦ φ.hom (1 : R0)
          invFun := fun m ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton R0 _ m)
          left_inv := fun φ ↦ ModuleCat.hom_ext (LinearMap.ext fun r ↦ by
            change r • φ.hom (1 : R0) = φ.hom r; rw [← map_smul, smul_eq_mul, mul_one])
          right_inv := fun m ↦ @one_smul R0 (F.obj.obj U) _ _ m })
        (fun _ ↦ by ext φ; rfl)
    exact Presieve.isSheaf_iso S.smallEtaleTopology e (F.property (ModuleCat.of R0 R0))

/-- Vanishing `R^q j_* (μ_{ℓ^m}^{⊗ k}) = 0` for all `q ≥ 2` and all `k : ℕ`. -/
theorem isZero_genericHigherDirectImage_tateTwist (R K : Type u) [CommRing R] [IsDomain R]
    [IsLocallyDVR R] [Field K] [Algebra R K] [IsFractionRing R K]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : R)) (m k q : ℕ) (hq : 2 ≤ q) :
    Limits.IsZero ((genericHigherDirectImage R K q).obj
      (tateTwistAbEtaleSheaf (specScheme K) (ℓ ^ m) k)) :=
  isZero_genericHigherDirectImage_of_torsion R K ℓ hℓ
    (tateTwistAbEtaleSheaf (specScheme K) (ℓ ^ m) k) (fun z ↦ ⟨m, by
    obtain ⟨U, u, s, rfl⟩ := (fieldPoint K).toPresheafFiber_jointly_surjective
      (P := (tateTwistAbEtaleSheaf (specScheme K) (ℓ ^ m) k).obj) z
    have hs : (ℓ ^ m) • s = 0 := by
      let sM : (tateTwistEtaleSheaf (specScheme K) (ℓ ^ m) k).obj.obj (op U) := s
      have h1 : ((ℓ ^ m : ℕ) : ZModULift.{u} (ℓ ^ m)) • sM = (ℓ ^ m) • sM :=
        Nat.cast_smul_eq_nsmul (ZModULift.{u} (ℓ ^ m)) (ℓ ^ m) sM
      have h0 : ((ℓ ^ m : ℕ) : ZModULift.{u} (ℓ ^ m)) = 0 := ULift.ext (ZMod.natCast_self (ℓ ^ m))
      change (ℓ ^ m) • sM = 0; rw [← h1, h0, zero_smul]
    exact (map_nsmul ((fieldPoint K).toPresheafFiber U u
      (tateTwistAbEtaleSheaf (specScheme K) (ℓ ^ m) k).obj).hom (ℓ ^ m) s).symm.trans
      ((congrArg _ hs).trans (map_zero _))⟩) q hq

/-! ### Section 2: Stalks of `𝔾_m` & `j_* 𝔾_{m,K}`, `Mono (gmToGenericPushGm)`, and `j_* μ_n` -/

/-- Transport `IsDiscreteValuationRing` along a ring isomorphism. -/
lemma isDiscreteValuationRing_of_ringEquiv {A B : Type u} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] (e : A ≃+* B) :
    IsDiscreteValuationRing A := by
  have _ : IsPrincipalIdealRing A :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
  have _ : IsLocalRing A := IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective
  refine ⟨fun hbot ↦ IsDiscreteValuationRing.not_a_field B ?_⟩
  rw [eq_bot_iff] at hbot ⊢; intro b hb
  have hmem : e.symm b ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal]; intro hu
    exact (IsLocalRing.mem_maximalIdeal _).mp hb (e.apply_symm_apply b ▸ hu.map e)
  exact Ideal.mem_bot.mpr (e.symm.injective
    ((Ideal.mem_bot.mp (hbot hmem)).trans (map_zero e.symm).symm))

/-- Basic open `D(r) = Spec (Localization.Away r)` as an object of `(Spec R)_ét`. -/
@[expose] def awayEtale {R : Type u} [CommRing R] (r : R) : (specScheme R).Etale :=
  MorphismProperty.Over.mk _ (specHom (algebraMap R (Localization.Away r)))
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway r)))

/-- The image of `r` in `Γ(D(r), ⊤)` is a unit. -/
lemma awayEtale_isUnit {R : Type u} [CommRing R] (r : R) :
    IsUnit ((awayEtale r).hom.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)) := by
  have hnat := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) r
  simp only [ConcreteCategory.comp_apply] at hnat
  change IsUnit ((specHom (algebraMap R (Localization.Away r))).appTop.hom
    ((Scheme.ΓSpecIso (.of R)).inv.hom r))
  rw [← hnat]; exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r).map _

/-- Geometric fiber point of `D(r)` over `Spec Ω` when `r` maps to a unit in `Ω`. -/
@[expose] def awayFiberPt {R Ω : Type u} [CommRing R] [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
    (r : R) (hr : IsUnit (algebraMap R Ω r)) : (shSitePoint R Ω).fiber.obj (awayEtale r) :=
  Over.homMk
    (specHom (IsLocalization.Away.lift (S := Localization.Away r) r (g := algebraMap R Ω) hr))
    ((specHom_comp _ _).trans (specHom_eq fun x ↦ IsLocalization.lift_eq _ x))

/-- Constant unit section of `j_* 𝔾_{m, Spec K}` induced by `u ∈ Kˣ`. -/
@[expose] def genericUnitSec {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    (U : (specScheme R).Etale) (u : Kˣ) :
    ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))).obj.obj (op U) :=
  Additive.ofMul (Units.map (((genericBaseChange R K).obj U).hom.appTop.hom.comp
    (Scheme.ΓSpecIso (.of K)).inv.hom).toMonoidHom u)

/-- `genericUnitSec` of `1 ∈ Kˣ` is the zero section in additive notation. -/
@[simp] lemma genericUnitSec_one {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    (U : (specScheme R).Etale) : genericUnitSec (R := R) (K := K) U 1 = 0 :=
  Additive.toMul.injective (Units.ext (map_one _))

/-- Restriction of `genericUnitSec` along `f : U ⟶ V` is `genericUnitSec`. -/
lemma genericUnitSec_natural {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {U V : (specScheme R).Etale} (f : U ⟶ V) (u : Kˣ) :
    (((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))).obj.map f.op).hom
      (genericUnitSec V u) = genericUnitSec U u := by
  apply Additive.toMul.injective; apply Units.ext
  change (((genericBaseChange R K).map f).left.appTop.hom)
      ((((genericBaseChange R K).obj V).hom.appTop.hom) ((Scheme.ΓSpecIso (.of K)).inv.hom u.1)) =
    (((genericBaseChange R K).obj U).hom.appTop.hom) ((Scheme.ΓSpecIso (.of K)).inv.hom u.1)
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
    MorphismProperty.Over.w ((genericBaseChange R K).map f)]

section GmAndMuStalks

variable (R : Type u) [CommRing R] [IsDomain R] (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] [IsDomain (shRing R Ω)]

/-- Canonical stalk identifications `(𝔾_m)_Ω ≃+ (R^{sh})ˣ` and `(j_* 𝔾_{m,K})_Ω ≃+ (Frac R^{sh})ˣ`
compatible with `gmToGenericPushGm` and `genericUnitSec`. -/
theorem exists_gm_and_genericPushGm_stalkEquivs
    (hRV : Function.Injective (algebraMap R (shRing R Ω))) :
    ∃ (eR : Additive (shRing R Ω)ˣ ≃+
          ((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj (gmEtaleSheaf (specScheme R)))
      (eK : Additive (FractionRing (shRing R Ω))ˣ ≃+
          ((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj
            ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K)))),
      (∀ u : Additive (shRing R Ω)ˣ,
        (((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).map
          (gmToGenericPushGm R K)).hom (eR u) =
          eK (Additive.ofMul (Units.map
            (algebraMap (shRing R Ω) (FractionRing (shRing R Ω))).toMonoidHom u.toMul))) ∧
      (∀ (B : Neighbourhood R Ω) (s : (gmEtaleSheaf (specScheme R)).obj.obj (op (nbhdToEtale B))),
        (eR.symm ((shSitePoint R Ω).toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B)
          (gmEtaleSheaf (specScheme R)).obj s)).toMul.1 =
          stage R Ω B ((Scheme.ΓSpecIso (.of B.obj.left)).hom.hom s.toMul.1)) ∧
      (∀ (U : (specScheme R).Etale) (u : (shSitePoint R Ω).fiber.obj U) (c : Kˣ),
        eK.symm ((shSitePoint R Ω).toPresheafFiber U u
          ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))).obj (genericUnitSec U c)) =
          Additive.ofMul (Units.map (@algebraMap K (FractionRing (shRing R Ω)) _ _
            (shFracAlgebra R Ω K hRV)).toMonoidHom c)) := by
  let _ := shFracAlgebra R Ω K hRV
  let Φ := shSitePoint R Ω; let H := shLocalGaloisSubgroup R Ω K hRV
  let PR := (gmEtaleSheaf (specScheme R)).obj
  let PK := ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))).obj
  let Y₁ := fieldStalkTopRep K (gmEtaleSheaf (specScheme K))
  obtain ⟨hbijGm, heGm⟩ := bijective_and_smul_gmFieldStalkEval K
  let eGm : FieldEtaleStalk K (gmEtaleSheaf (specScheme K)) ≃+ UnitsCoeff K :=
    AddEquiv.ofBijective (gmFieldStalkEval K).hom hbijGm
  obtain ⟨eGal, heGal⟩ := exists_genericPushGaloisStalkEquiv R Ω K hRV Y₁
    (ofDiscreteModule_isSmoothDiscrete (R := ℤ) (G := AbsoluteGaloisGroup K) _)
  let eSh := (genericPushforward R K).mapIso (sheafIsoGaloisSheaf K (gmEtaleSheaf (specScheme K)))
  let eSt : (Φ.sheafFiber (A := AddCommGrpCat.{u})).obj
        ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))) ≃+
      (Φ.sheafFiber (A := AddCommGrpCat.{u})).obj
        ((genericPushforward R K).obj (galoisSheaf K Y₁)) :=
    AddEquiv.ofBijective ((Φ.sheafFiber (A := AddCommGrpCat.{u})).map eSh.hom).hom
      (ConcreteCategory.bijective_of_isIso _)
  let eInv : topRepHInv H Y₁ ≃+ ContCohomology.H0 H (UnitsCoeff K) :=
    { toFun := fun x ↦ ⟨eGm x.1, fun h ↦ (heGm h.1 x.1).symm.trans (congrArg eGm (x.2 h))⟩
      invFun := fun y ↦ ⟨eGm.symm y.1, fun h ↦ eGm.injective <| by
        have h1 := heGm h.1 (eGm.symm y.1)
        have h2 : eGm (eGm.symm y.1) = y.1 := eGm.apply_symm_apply _
        change (gmFieldStalkEval K).hom (h.1 • eGm.symm y.1) =
          (gmFieldStalkEval K).hom (eGm.symm y.1)
        rw [h1, show (gmFieldStalkEval K).hom (eGm.symm y.1) = y.1 from h2]
        exact (Subgroup.smul_def h y.1).symm.trans (y.2 h)⟩
      left_inv := fun x ↦ Subtype.ext (eGm.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eGm.apply_symm_apply y.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eGm _ _) }
  let eEmb : Additive (FractionRing (shRing R Ω))ˣ ≃+ ContCohomology.H0 H (UnitsCoeff K) :=
    embeddedUnitsEquivInvariants K (FractionRing (shRing R Ω)) (shFracEmb R Ω K hRV)
  let eK : Additive (FractionRing (shRing R Ω))ˣ ≃+
      (Φ.sheafFiber (A := AddCommGrpCat.{u})).obj
        ((genericPushforward R K).obj (gmEtaleSheaf (specScheme K))) :=
    (eEmb.trans eInv.symm).trans (eGal.trans eSt.symm)
  have heK_nbhd (B : Neighbourhood R Ω) (s : PK.obj (op (nbhdToEtale B))) :
      shFracEmb R Ω K hRV
        ((eK.symm (Φ.toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B) PK s)).toMul :
          FractionRing (shRing R Ω)) =
      (Scheme.ΓSpecIso (.of (SeparableClosure K))).hom.hom
        ((uNbhd R Ω K hRV B).left.appTop.hom s.toMul.1) := by
    have h1 := ConcreteCategory.congr_hom
      (Φ.toPresheafFiber_naturality eSh.hom.hom (nbhdToEtale B) (nbhdFiberPt B)) s
    simp only [ConcreteCategory.comp_apply] at h1
    have h2 : (eGal.symm (eSt ((Φ.toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B) PK).hom s))).1 =
        ((fieldPoint K).toPresheafFiber ((genericBaseChange R K).obj (nbhdToEtale B))
          (uNbhd R Ω K hRV B) (gmEtaleSheaf (specScheme K)).obj).hom s := by
      change (eGal.symm (((Φ.presheafFiber (A := AddCommGrpCat.{u})).map eSh.hom.hom).hom
        ((Φ.toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B) PK).hom s))).1 = _
      rw [h1]; exact heGal B _
    have h3 : (eEmb (eK.symm ((Φ.toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B) PK).hom s))).1 =
        eGm (((fieldPoint K).toPresheafFiber ((genericBaseChange R K).obj (nbhdToEtale B))
          (uNbhd R Ω K hRV B) (gmEtaleSheaf (specScheme K)).obj).hom s) := by
      have hek : eEmb (eK.symm ((Φ.toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B) PK).hom s)) =
          eInv (eGal.symm
            (eSt ((Φ.toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B) PK).hom s))) := by
        dsimp only [eK, AddEquiv.symm_trans_apply, AddEquiv.symm_symm]
        exact eEmb.apply_symm_apply _
      exact (congrArg Subtype.val hek).trans (congrArg eGm h2)
    have h4 := congrArg (fun z : UnitsCoeff K ↦ (z.toMul : SeparableClosure K)) h3
    rw [show (eEmb (eK.symm ((Φ.toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B) PK).hom s))).1 =
        embeddedUnitsInvariants K (FractionRing (shRing R Ω)) (shFracEmb R Ω K hRV)
          (eK.symm ((Φ.toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B) PK).hom s)).toMul from
      congrArg Subtype.val (embeddedUnitsEquivInvariants_apply K _ (shFracEmb R Ω K hRV) _)] at h4
    rw [toMul_coe_embeddedUnitsInvariants] at h4
    exact h4.trans (gmFieldStalkEval_apply K _ (uNbhd R Ω K hRV B) s)
  let evalHom (B : Neighbourhood R Ω) : PR.obj (op (nbhdToEtale B)) →+ Additive (shRing R Ω)ˣ :=
    (Units.map ((stage R Ω B).toRingHom.comp
      (Scheme.ΓSpecIso (.of B.obj.left)).hom.hom).toMonoidHom).toAdditive
  have heval_nat {B C : Neighbourhood R Ω} (g : B ⟶ C) (s : PR.obj (op (nbhdToEtale B))) :
      evalHom C ((PR.map (nbhdHomToEtale g).op).hom s) = evalHom B s := by
    apply Additive.toMul.injective; apply Units.ext
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g.hom.left.hom.toRingHom)) s.toMul.1
    change stage R Ω C ((Scheme.ΓSpecIso (.of C.obj.left)).hom.hom
      ((specHom g.hom.left.hom.toRingHom).appTop.hom s.toMul.1)) = _
    rw [show (Scheme.ΓSpecIso (.of C.obj.left)).hom.hom
        ((specHom g.hom.left.hom.toRingHom).appTop.hom s.toMul.1) =
        g.hom.left.hom ((Scheme.ΓSpecIso (.of B.obj.left)).hom.hom s.toMul.1) from hnat]
    exact stage_hom_apply R Ω g _
  have hkillR {B : Neighbourhood R Ω} (s : PR.obj (op (nbhdToEtale B))) (hs : evalHom B s = 0) :
      (Φ.toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B) PR).hom s = 0 := by
    have hs1 : stage R Ω B ((Scheme.ΓSpecIso (.of B.obj.left)).hom.hom s.toMul.1) = 1 :=
      congrArg (fun z : Additive (shRing R Ω)ˣ ↦ (z.toMul : shRing R Ω)) hs
    obtain ⟨C, g, hg⟩ := exists_nbhd_map_eq_zero _
      (show stage R Ω B ((Scheme.ΓSpecIso (.of B.obj.left)).hom.hom s.toMul.1 - 1) = 0 by
        rw [map_sub, map_one, hs1, sub_self])
    have hmap0 : (PR.map (nbhdHomToEtale g).op).hom s = 0 := Additive.toMul.injective (Units.ext (by
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of C.obj.left)).hom).1
      have hnat := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g.hom.left.hom.toRingHom)) s.toMul.1
      change (Scheme.ΓSpecIso (.of C.obj.left)).hom.hom
          ((specHom g.hom.left.hom.toRingHom).appTop.hom s.toMul.1) =
        (Scheme.ΓSpecIso (.of C.obj.left)).hom.hom 1
      rw [show (Scheme.ΓSpecIso (.of C.obj.left)).hom.hom
          ((specHom g.hom.left.hom.toRingHom).appTop.hom s.toMul.1) =
          g.hom.left.hom ((Scheme.ΓSpecIso (.of B.obj.left)).hom.hom s.toMul.1) from hnat, map_one]
      rw [map_sub, map_one, sub_eq_zero] at hg; exact hg))
    have hw := ConcreteCategory.congr_hom
      (Φ.toPresheafFiber_w (nbhdHomToEtale g) (nbhdFiberPt C) PR) s
    simp only [ConcreteCategory.comp_apply] at hw
    rw [nbhdHomToEtale_fiber, hmap0, map_zero] at hw; exact hw.symm
  have hrepR (u : Additive (shRing R Ω)ˣ) :
      ∃ (C : Neighbourhood R Ω) (s : PR.obj (op (nbhdToEtale C))), evalHom C s = u := by
    obtain ⟨B, f, hf⟩ := exists_stage_family R Ω
      (fun b : Bool ↦ if b then u.toMul.1 else u.toMul⁻¹.1)
    obtain ⟨C, g, hg⟩ := exists_nbhd_map_eq_zero _
      (show stage R Ω B (f true * f false - 1) = 0 by
        rw [map_sub, map_mul, map_one, hf true, hf false]; simp)
    rw [map_sub, map_mul, map_one, sub_eq_zero] at hg
    let aC : (C.obj.left)ˣ := ⟨g.hom.left.hom (f true), g.hom.left.hom (f false), hg,
      (mul_comm _ _).trans hg⟩
    let sC : PR.obj (op (nbhdToEtale C)) :=
      Additive.ofMul (Units.map (Scheme.ΓSpecIso (.of C.obj.left)).inv.hom.toMonoidHom aC)
    refine ⟨C, sC, Additive.toMul.injective (Units.ext ?_)⟩
    change stage R Ω C (((Scheme.ΓSpecIso (.of C.obj.left)).inv ≫
      (Scheme.ΓSpecIso (.of C.obj.left)).hom).hom aC.1) = u.toMul.1
    rw [Iso.inv_hom_id]; exact (stage_hom_apply R Ω g (f true)).trans (hf true)
  obtain ⟨eR, heR⟩ := exists_stalkEquiv_of_nbhdEval PR evalHom heval_nat hkillR hrepR
  refine ⟨eR, eK, fun u ↦ ?_, fun B s ↦ congrArg (fun z : Additive (shRing R Ω)ˣ ↦ z.toMul.1)
    (heR B s), fun U v c ↦ ?_⟩
  · obtain ⟨B, s, hs⟩ := hrepR u
    have heRu : eR u = (Φ.toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B) PR).hom s :=
      eR.symm.injective ((eR.symm_apply_apply u).trans ((heR B s).trans hs).symm)
    change ((Φ.sheafFiber (A := AddCommGrpCat.{u})).map (gmToGenericPushGm R K)).hom (eR u) = _
    rw [heRu]; apply eK.symm.injective; rw [eK.symm_apply_apply]
    apply Additive.toMul.injective; apply Units.ext; apply (shFracEmb R Ω K hRV).injective
    have hnat := ConcreteCategory.congr_hom
      (Φ.toPresheafFiber_naturality (gmToGenericPushGm R K).hom (nbhdToEtale B) (nbhdFiberPt B)) s
    simp only [ConcreteCategory.comp_apply] at hnat
    change shFracEmb R Ω K hRV ((eK.symm (((Φ.presheafFiber (A := AddCommGrpCat.{u})).map
      (gmToGenericPushGm R K).hom).hom ((Φ.toPresheafFiber (nbhdToEtale B)
        (nbhdFiberPt B) PR).hom s))).toMul.1) = _
    rw [hnat, heK_nbhd B]
    have htop : (uNbhd R Ω K hRV B).left.appTop.hom
        ((genericBaseChangeProj R K (nbhdToEtale B)).appTop.hom s.toMul.1) =
        ((uNbhd R Ω K hRV B).left ≫ genericBaseChangeProj R K (nbhdToEtale B)).appTop.hom
          s.toMul.1 :=
      (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop
        (X := specScheme (SeparableClosure K))
        (Y := ((genericBaseChange R K).obj (nbhdToEtale B)).left)
        (Z := (nbhdToEtale B).left)
        (uNbhd R Ω K hRV B).left (genericBaseChangeProj R K (nbhdToEtale B))) s.toMul.1).symm
    change (Scheme.ΓSpecIso (.of (SeparableClosure K))).hom.hom
      ((uNbhd R Ω K hRV B).left.appTop.hom
        ((genericBaseChangeProj R K (nbhdToEtale B)).appTop.hom s.toMul.1)) = _
    rw [htop, uNbhd_left_proj R Ω K hRV B, specHom_comp]
    refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom ((shToKsRingHom R Ω K hRV).comp (stage R Ω B).toRingHom)))
      s.toMul.1).trans ?_
    exact congrArg (fun z : Additive (shRing R Ω)ˣ ↦
      shFracEmb R Ω K hRV (algebraMap (shRing R Ω) (FractionRing (shRing R Ω)) z.toMul.1)) hs
  · obtain ⟨B, i, _, hiU, hiu⟩ := exists_affineChartNbhd R Ω U v
    let fBU : nbhdToEtale B ⟶ U := MorphismProperty.Over.homMk i hiU
    have hfBU : Φ.fiber.map fBU (nbhdFiberPt B) = v := Over.OverMorphism.ext hiu
    have hw := ConcreteCategory.congr_hom
      (Φ.toPresheafFiber_w fBU (nbhdFiberPt B) PK) (genericUnitSec U c)
    simp only [ConcreteCategory.comp_apply] at hw
    rw [hfBU, genericUnitSec_natural fBU c] at hw
    apply Additive.toMul.injective; apply Units.ext; apply (shFracEmb R Ω K hRV).injective
    change shFracEmb R Ω K hRV
      ((eK.symm ((Φ.toPresheafFiber U v PK).hom (genericUnitSec U c))).toMul.1) = _
    rw [← hw, heK_nbhd B]
    have htop : (uNbhd R Ω K hRV B).left.appTop.hom
        (((genericBaseChange R K).obj (nbhdToEtale B)).hom.appTop.hom
          ((Scheme.ΓSpecIso (.of K)).inv.hom c.1)) =
        ((uNbhd R Ω K hRV B).left ≫
          ((genericBaseChange R K).obj (nbhdToEtale B)).hom).appTop.hom
          ((Scheme.ΓSpecIso (.of K)).inv.hom c.1) :=
      (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop
        (X := specScheme (SeparableClosure K))
        (Y := ((genericBaseChange R K).obj (nbhdToEtale B)).left)
        (Z := specScheme K)
        (uNbhd R Ω K hRV B).left ((genericBaseChange R K).obj (nbhdToEtale B)).hom)
        ((Scheme.ΓSpecIso (.of K)).inv.hom c.1)).symm
    have hw_u : (uNbhd R Ω K hRV B).left ≫ ((genericBaseChange R K).obj (nbhdToEtale B)).hom =
        specHom (algebraMap K (SeparableClosure K)) := Over.w (uNbhd R Ω K hRV B)
    change (Scheme.ΓSpecIso (.of (SeparableClosure K))).hom.hom
      ((uNbhd R Ω K hRV B).left.appTop.hom
        (((genericBaseChange R K).obj (nbhdToEtale B)).hom.appTop.hom
          ((Scheme.ΓSpecIso (.of K)).inv.hom c.1))) = _
    rw [htop, hw_u]
    refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (algebraMap K (SeparableClosure K))))
      ((Scheme.ΓSpecIso (.of K)).inv.hom c.1)).trans ?_
    change algebraMap K (SeparableClosure K)
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (Scheme.ΓSpecIso (.of K)).hom).hom c.1) = _
    rw [Iso.inv_hom_id]; exact ((shFracEmb R Ω K hRV).commutes c.1).symm

end GmAndMuStalks

/-- A morphism of étale abelian sheaves on `Spec R` is zero if all geometric stalks vanish. -/
lemma eq_zero_of_forall_ptGeomHom {R : Type u} [CommRing R] {F G : EtSh R} (f : F ⟶ G)
    (hf : ∀ x : PrimeSpectrum R, ((shSitePoint R (ptSepClos R x)).sheafFiber
      (A := AddCommGrpCat.{u})).map f = 0) : f = 0 := by
  have hIm : Limits.IsZero (image f) := isZero_of_forall_ptGeomHom fun x ↦ by
    let fib := (shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})
    have h1 : fib.map (image.ι f) = 0 := by
      rw [← cancel_epi (fib.map (factorThruImage f)), comp_zero, ← fib.map_comp, image.fac, hf x]
    have hid : 𝟙 (fib.obj (image f)) = 0 := by
      rw [← cancel_mono (fib.map (image.ι f)), Category.id_comp, zero_comp, h1]
    exact AddCommGrpCat.isZero_iff_subsingleton.mp ((Limits.IsZero.iff_id_eq_zero _).mpr hid)
  rw [← image.fac f, hIm.eq_of_src (image.ι f) 0, comp_zero]

/-- A morphism of étale abelian sheaves on `Spec R` is an isomorphism if all stalks are. -/
lemma isIso_of_forall_ptGeomHom {R : Type u} [CommRing R] {F G : EtSh R} (f : F ⟶ G)
    (hf : ∀ x : PrimeSpectrum R, IsIso (((shSitePoint R (ptSepClos R x)).sheafFiber
      (A := AddCommGrpCat.{u})).map f)) : IsIso f := by
  have hK : Limits.IsZero (kernel f) := isZero_of_forall_ptGeomHom fun x ↦ by
    let fib := (shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})
    have : IsIso (fib.map f) := hf x
    exact AddCommGrpCat.isZero_iff_subsingleton.mp
      ((Limits.isZero_zero _).of_iso
        ((PreservesKernel.iso fib f).trans (kernel.ofMono (fib.map f))))
  have hC : Limits.IsZero (cokernel f) := isZero_of_forall_ptGeomHom fun x ↦ by
    let fib := (shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})
    have : IsIso (fib.map f) := hf x
    exact AddCommGrpCat.isZero_iff_subsingleton.mp ((Limits.isZero_zero _).of_iso
      ((PreservesCokernel.iso fib f).trans (cokernel.ofEpi (fib.map f))))
  have : Mono f := Preadditive.mono_of_kernel_zero (hK.eq_of_src _ _)
  have : Epi f := Preadditive.epi_of_cokernel_zero (hC.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi f

/-- `gmToGenericPushGm R K : 𝔾_{m, Spec R} ⟶ j_* 𝔾_{m, Spec K}` is a monomorphism. -/
theorem mono_gmToGenericPushGm (R K : Type u) [CommRing R] [IsDomain R] [IsLocallyDVR R]
    [Field K] [Algebra R K] [IsFractionRing R K] : Mono (gmToGenericPushGm R K) := by
  have hK : Limits.IsZero (kernel (gmToGenericPushGm R K)) := isZero_of_forall_ptGeomHom fun x ↦ by
    have _ := isScalarTower_ptSepClos R x; have _ := isLocalHom_ptSepClos R x
    obtain ⟨hDom, hRV⟩ := isDomain_and_injective_shRing_atPrime R x.asIdeal (ptSepClos R x)
    let _ : IsDomain (shRing R (ptSepClos R x)) := hDom
    obtain ⟨eR, eK, hcompat, -, -⟩ :=
      exists_gm_and_genericPushGm_stalkEquivs R (ptSepClos R x) K hRV
    let fib := (shSitePoint R (ptSepClos R x)).sheafFiber (A := AddCommGrpCat.{u})
    have hinj : Function.Injective (fib.map (gmToGenericPushGm R K)).hom := fun a b hab ↦ by
      apply eR.symm.injective; apply Additive.toMul.injective; apply Units.ext
      apply IsFractionRing.injective (shRing R (ptSepClos R x))
        (FractionRing (shRing R (ptSepClos R x)))
      have h1 := hcompat (eR.symm a); have h2 := hcompat (eR.symm b)
      rw [eR.apply_symm_apply] at h1 h2
      exact congrArg (fun z : Additive (FractionRing (shRing R (ptSepClos R x)))ˣ ↦ z.toMul.1)
        (eK.injective (h1.symm.trans (hab.trans h2)))
    have : Mono (fib.map (gmToGenericPushGm R K)) := (AddCommGrpCat.mono_iff_injective _).mpr hinj
    exact AddCommGrpCat.isZero_iff_subsingleton.mp ((Limits.isZero_zero _).of_iso
      ((PreservesKernel.iso fib _).trans (kernel.ofMono (fib.map (gmToGenericPushGm R K)))))
  exact Preadditive.mono_of_kernel_zero (hK.eq_of_src _ _)

private lemma exists_shRing_preimage_of_isIntegral (R : Type u) [CommRing R] [IsDomain R]
    [IsLocallyDVR R] (x : PrimeSpectrum R) [IsDomain (shRing R (ptSepClos R x))]
    {w : FractionRing (shRing R (ptSepClos R x))} (hw : IsIntegral (shRing R (ptSepClos R x)) w) :
    ∃ a : shRing R (ptSepClos R x), algebraMap (shRing R (ptSepClos R x)) _ a = w := by
  let Ω := ptSepClos R x; have _ := isScalarTower_ptSepClos R x; have _ := isLocalHom_ptSepClos R x
  by_cases hx0 : x.asIdeal = ⊥
  · exact (algebraMap_bijective_of_ringEquiv_field (shRingEquivPtSepClosOfBot x hx0)).2 w
  · have _ : IsDiscreteValuationRing (Localization.AtPrime x.asIdeal) :=
      IsLocallyDVR.isDiscreteValuationRing_atPrime x.asIdeal hx0
    have _ : IsDiscreteValuationRing (shRing (Localization.AtPrime x.asIdeal) Ω) := inferInstance
    have _ : IsDiscreteValuationRing (shRing R Ω) :=
      isDiscreteValuationRing_of_ringEquiv
        (localizationRingEquiv R Ω x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal))
    exact IsIntegrallyClosed.isIntegral_iff.mp hw

private lemma exists_mu_stalk_preimage (R : Type u) [CommRing R] (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (n : ℕ)
    (eR : Additive (shRing R Ω)ˣ ≃+
      ((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj (gmEtaleSheaf (specScheme R)))
    (heR_nbhd : ∀ (B : Neighbourhood R Ω)
      (s : (gmEtaleSheaf (specScheme R)).obj.obj (op (nbhdToEtale B))),
      (eR.symm ((shSitePoint R Ω).toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B)
        (gmEtaleSheaf (specScheme R)).obj s)).toMul.1 =
        stage R Ω B ((Scheme.ΓSpecIso (.of B.obj.left)).hom.hom s.toMul.1))
    (u : (shRing R Ω)ˣ) (hun : u.1 ^ n = 1) :
    ∃ t : ((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj
        (muEtaleSheaf (specScheme R) n),
      (((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).map
        (etaleMuToGm (specScheme R) n)).hom t = eR (Additive.ofMul u) := by
  let Φ := shSitePoint R Ω
  obtain ⟨U, uU, sU, hsU⟩ := Φ.toPresheafFiber_jointly_surjective
    (P := (gmEtaleSheaf (specScheme R)).obj) (eR (Additive.ofMul u))
  obtain ⟨B, i, _, hiU, hiu⟩ := exists_affineChartNbhd R Ω U uU
  let fBU : nbhdToEtale B ⟶ U := MorphismProperty.Over.homMk i hiU
  have hfBU : Φ.fiber.map fBU (nbhdFiberPt B) = uU := Over.OverMorphism.ext hiu
  let sB := ((gmEtaleSheaf (specScheme R)).obj.map fBU.op).hom sU
  have hsB_germ : (Φ.toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B)
      (gmEtaleSheaf (specScheme R)).obj).hom sB = eR (Additive.ofMul u) := by
    have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w fBU (nbhdFiberPt B) _) sU
    simp only [ConcreteCategory.comp_apply] at hw
    rw [hfBU, hsU] at hw; exact hw
  have hsB_stage : stage R Ω B ((Scheme.ΓSpecIso (.of B.obj.left)).hom.hom sB.toMul.1) = u.1 := by
    have h1 := heR_nbhd B sB; rw [hsB_germ, eR.symm_apply_apply] at h1; exact h1.symm
  obtain ⟨C, g, hg⟩ := exists_nbhd_map_eq_zero _
    (show stage R Ω B (((Scheme.ΓSpecIso (.of B.obj.left)).hom.hom sB.toMul.1) ^ n - 1) = 0 by
      rw [map_sub, map_pow, map_one, hsB_stage, hun, sub_self])
  let sC : Additive Γ((nbhdToEtale C).left, ⊤)ˣ :=
    ((gmEtaleSheaf (specScheme R)).obj.map (nbhdHomToEtale g).op).hom sB
  have hsC_pow : sC.toMul ^ n = 1 := Units.ext (by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of C.obj.left)).hom).1
    have hnat : (Scheme.ΓSpecIso (.of C.obj.left)).hom.hom
        ((specHom g.hom.left.hom.toRingHom).appTop.hom sB.toMul.1) =
        g.hom.left.hom ((Scheme.ΓSpecIso (.of B.obj.left)).hom.hom sB.toMul.1) :=
      ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g.hom.left.hom.toRingHom)) sB.toMul.1
    change (Scheme.ΓSpecIso (.of C.obj.left)).hom.hom
        (((specHom g.hom.left.hom.toRingHom).appTop.hom sB.toMul.1) ^ n) =
      (Scheme.ΓSpecIso (.of C.obj.left)).hom.hom 1
    rw [map_pow, map_one, hnat]; rw [map_sub, map_pow, map_one, sub_eq_zero] at hg; exact hg)
  let tC : (muEtaleSheaf (specScheme R) n).obj.obj (op (nbhdToEtale C)) :=
    Additive.ofMul ⟨sC.toMul, (mem_rootsOfUnity n _).mpr hsC_pow⟩
  refine ⟨(Φ.toPresheafFiber (nbhdToEtale C) (nbhdFiberPt C)
    (muEtaleSheaf (specScheme R) n).obj).hom tC, ?_⟩
  have hmu_nat := ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality
    (etaleMuToGm (specScheme R) n).hom (nbhdToEtale C) (nbhdFiberPt C)) tC
  simp only [ConcreteCategory.comp_apply] at hmu_nat
  have hmt : ((etaleMuToGm (specScheme R) n).hom.app (op (nbhdToEtale C))).hom tC = sC :=
    Additive.toMul.injective (etaleMuToGm_app_apply (specScheme R) n (nbhdToEtale C) tC)
  have hwC := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w (nbhdHomToEtale g) (nbhdFiberPt C)
    (gmEtaleSheaf (specScheme R)).obj) sB
  simp only [ConcreteCategory.comp_apply] at hwC
  rw [nbhdHomToEtale_fiber, hsB_germ] at hwC
  exact hmu_nat.trans ((congrArg _ hmt).trans hwC)

/-- `muToGenericPushMu R K n : μ_{n, Spec R} ⟶ j_* μ_{n, Spec K}` is an isomorphism for `n ≠ 0`
whenever `R` is locally a DVR. -/
theorem isIso_muToGenericPushMu (R K : Type u) [CommRing R] [IsDomain R] [IsLocallyDVR R]
    [Field K] [Algebra R K] [IsFractionRing R K] (n : ℕ) (hn : n ≠ 0) :
    IsIso (muToGenericPushMu R K n) := by
  apply isIso_of_forall_ptGeomHom; intro x
  let Ω := ptSepClos R x; let Φ := shSitePoint R Ω
  let fib := Φ.sheafFiber (A := AddCommGrpCat.{u})
  have _ := isScalarTower_ptSepClos R x; have _ := isLocalHom_ptSepClos R x
  obtain ⟨hDom, hRV⟩ := isDomain_and_injective_shRing_atPrime R x.asIdeal Ω
  let _ : IsDomain (shRing R Ω) := hDom
  obtain ⟨eR, eK, hcompat, heR_nbhd, -⟩ := exists_gm_and_genericPushGm_stalkEquivs R Ω K hRV
  have hsq : muToGenericPushMu R K n ≫ (genericPushforward R K).map (etaleMuToGm (specScheme K) n) =
      etaleMuToGm (specScheme R) n ≫ gmToGenericPushGm R K := by
    apply CategoryTheory.Sheaf.hom_ext; ext U s
    rcases U with ⟨U⟩
    apply Additive.toMul.injective; apply Units.ext
    have hL : Additive.toMul (((etaleMuToGm (specScheme K) n).hom.app
        (op ((genericBaseChange R K).obj U))).hom
          (((muToGenericPushMu R K n).hom.app (op U)).hom s)) =
        (((muToGenericPushMu R K n).hom.app (op U)).hom s).toMul.1 :=
      etaleMuToGm_app_apply (specScheme K) n ((genericBaseChange R K).obj U)
        (((muToGenericPushMu R K n).hom.app (op U)).hom s)
    have hR : Additive.toMul (((etaleMuToGm (specScheme R) n).hom.app (op U)).hom s) = s.toMul.1 :=
      etaleMuToGm_app_apply (specScheme R) n U s
    change (Additive.toMul (((etaleMuToGm (specScheme K) n).hom.app
        (op ((genericBaseChange R K).obj U))).hom
          (((muToGenericPushMu R K n).hom.app (op U)).hom s))).1 =
      (genericBaseChangeProj R K U).appTop.hom
        (Additive.toMul (((etaleMuToGm (specScheme R) n).hom.app (op U)).hom s)).1
    rw [hL, hR]; rfl
  have hmono_mu (S : Scheme.{u}) : Mono (etaleMuToGm S n) :=
    ⟨fun {Z} f g h ↦ Sheaf.hom_ext (NatTrans.ext (funext fun ⟨U⟩ ↦ AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun z ↦ Additive.toMul.injective (Subtype.ext (by
        have h1 : ((etaleMuToGm S n).hom.app (op U)).hom ((f.hom.app (op U)).hom z) =
            ((etaleMuToGm S n).hom.app (op U)).hom ((g.hom.app (op U)).hom z) :=
          congrArg (fun k : Z ⟶ gmEtaleSheaf S ↦ (k.hom.app (op U)).hom z) h
        have h2 := congrArg Additive.toMul h1
        exact (etaleMuToGm_app_apply S n U _).symm.trans
          (h2.trans (etaleMuToGm_app_apply S n U _)))))))⟩
  have _ : Mono (etaleMuToGm (specScheme R) n) := hmono_mu (specScheme R)
  have _ : Mono (etaleMuToGm (specScheme K) n) := hmono_mu (specScheme K)
  have _ : Mono (gmToGenericPushGm R K) := mono_gmToGenericPushGm R K
  have _ : Mono ((genericPushforward R K).map (etaleMuToGm (specScheme K) n)) :=
    (genericPushforward R K).map_mono _
  have hfib_sq : fib.map (muToGenericPushMu R K n) ≫
      fib.map ((genericPushforward R K).map (etaleMuToGm (specScheme K) n)) =
      fib.map (etaleMuToGm (specScheme R) n) ≫ fib.map (gmToGenericPushGm R K) := by
    rw [← fib.map_comp, ← fib.map_comp, hsq]
  have hinj : Function.Injective (fib.map (muToGenericPushMu R K n)).hom := by
    have _ : Mono (fib.map (etaleMuToGm (specScheme R) n) ≫ fib.map (gmToGenericPushGm R K)) :=
      mono_comp _ _
    have : Mono (fib.map (muToGenericPushMu R K n)) := mono_of_mono_fac hfib_sq
    exact (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have hsurj : Function.Surjective (fib.map (muToGenericPushMu R K n)).hom := fun y ↦ by
    have hny : n • y = 0 := by
      obtain ⟨U, u, s, rfl⟩ := Φ.toPresheafFiber_jointly_surjective
        (P := ((genericPushforward R K).obj (muEtaleSheaf (specScheme K) n)).obj) y
      have hs : n • s = 0 :=
        Additive.toMul.injective (Subtype.ext ((mem_rootsOfUnity n _).mp s.toMul.2))
      exact (map_nsmul (Φ.toPresheafFiber U u
        ((genericPushforward R K).obj (muEtaleSheaf (specScheme K) n)).obj).hom n s).symm.trans
        ((congrArg _ hs).trans (map_zero _))
    let z := (fib.map ((genericPushforward R K).map (etaleMuToGm (specScheme K) n))).hom y
    have hnz : n • z = 0 := by rw [← map_nsmul, hny, map_zero]
    let w : (FractionRing (shRing R Ω))ˣ := (eK.symm z).toMul
    have hwn : w ^ n = 1 := Additive.ofMul.injective (by
      change n • eK.symm z = 0; rw [← map_nsmul, hnz, map_zero])
    have hw_int : IsIntegral (shRing R Ω) w.1 :=
      ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn, by
        simp [show w.1 ^ n = 1 from congrArg Units.val hwn]⟩
    obtain ⟨a, ha⟩ := exists_shRing_preimage_of_isIntegral R x hw_int
    have han : a ^ n = 1 :=
      IsFractionRing.injective (shRing R Ω) (FractionRing (shRing R Ω)) (by
        rw [map_pow, ha, map_one]; exact congrArg Units.val hwn)
    let u : (shRing R Ω)ˣ := ⟨a, a ^ (n - 1),
      by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), han],
      by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), han]⟩
    obtain ⟨t, ht⟩ := exists_mu_stalk_preimage R Ω n eR heR_nbhd u han
    refine ⟨t, ((AddCommGrpCat.mono_iff_injective _).mp inferInstance :
      Function.Injective (fib.map ((genericPushforward R K).map
        (etaleMuToGm (specScheme K) n))).hom) ?_⟩
    have h1 := ConcreteCategory.congr_hom hfib_sq t
    simp only [ConcreteCategory.comp_apply] at h1
    refine h1.trans ?_; rw [ht, hcompat]
    have hwu : Additive.ofMul (Units.map (algebraMap (shRing R Ω) _).toMonoidHom u) = eK.symm z :=
      Additive.toMul.injective (Units.ext ha)
    exact (congrArg eK hwu).trans (eK.apply_symm_apply z)
  exact (AddEquiv.ofBijective _ ⟨hinj, hsurj⟩).toAddCommGrpIso.isIso_hom

end

end PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointVanishing
