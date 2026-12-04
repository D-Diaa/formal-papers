/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Iwasawa.LayerClassModule

import PaperLib.NumberTheory.Iwasawa.Nakayama
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.Compositum
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.NumberTheory.RamificationInertia.SeparableDegree
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Relative Norm Surjectivity, $\nu_{p, 0, k}(X)$-Kernels, and Uniform Rank in $\mathbb{Z}_p$-Towers

For a $\mathbb{Z}_p$-extension $L / F$ totally ramified at a nonempty finite set $S$ of primes of
$\mathcal{O}_F$ and unramified elsewhere, this module proves Washington's norm surjectivity, kernel
identity $\ker(N_{m, k}) = \nu_{p, 0, k}(X) \ker(N_{m, 0})$, and uniform $\Lambda$-rank bound.

## Main declarations

* `Iwasawa.exists_unramified_abelian_compositum`: unramified abelian base-change compositum.
* `Iwasawa.surjective_zpLayerPClassNorm`, `Iwasawa.ker_zpLayerPClassNorm_eq_nuSeries_smul`,
  `Iwasawa.exists_fin_span_zpLayerPClassGroup_eq_top`: norm surjectivity, kernel, and rank bound.
-/

public section
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial PowerSeries TauCeti
open scoped NumberField Topology Pointwise nonZeroDivisors Polynomial PowerSeries
open Iwasawa

namespace PaperLib.NumberTheory.Iwasawa

/-! ### 1. Galois Descent, Functoriality, and Reciprocity for `IsPHilbertField` -/

section PHilbertReciprocity

private lemma isGalois_and_unramifiedInf_of_isPHilbertField (p : ℕ) [Fact p.Prime]
    {F E M : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] [hinfE : IsUnramifiedAtInfinitePlaces F E]
    [Field M] [NumberField M] [Algebra E M] [IsAbelianGalois E M]
    [hinfEM : IsUnramifiedAtInfinitePlaces E M]
    [Algebra F M] [IsScalarTower F E M]
    {artin : pPrimaryClassSubgroup p E ≃* Gal(M/E)} (hM : IsPHilbertField p E M artin) :
    IsGalois F M ∧ IsUnramifiedAtInfinitePlaces F M := by
  have hinfM : IsUnramifiedAtInfinitePlaces F M := by
    refine ⟨fun w ↦ ?_⟩
    rw [InfinitePlace.isUnramified_iff]
    by_cases hv : (w.comap (algebraMap F M)).IsReal
    · left
      let wE := w.comap (algebraMap E M)
      have hwE_c : wE.comap (algebraMap F E) = w.comap (algebraMap F M) := by
        rw [← InfinitePlace.comap_comp, ← IsScalarTower.algebraMap_eq F E M]
      have hwE_r : wE.IsReal :=
        (InfinitePlace.isUnramified_iff.mp (hinfE.1 wE)).resolve_right fun hc ↦
          InfinitePlace.not_isReal_iff_isComplex.mpr (hwE_c ▸ hc) hv
      exact (InfinitePlace.isUnramified_iff.mp (hinfEM.1 w)).resolve_right fun hc ↦
        InfinitePlace.not_isReal_iff_isComplex.mpr hc hwE_r
    · exact .inr (InfinitePlace.not_isReal_iff_isComplex.mp hv)
  let ιE : E →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let : Algebra E (SeparableClosure F) := ιE.toRingHom.toAlgebra
  have : IsScalarTower F E (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq fun f ↦ (ιE.commutes f).symm
  have : Algebra.IsSeparable E (SeparableClosure F) :=
    Algebra.isSeparable_tower_top_of_isSeparable F E (SeparableClosure F)
  let ιME : M →ₐ[E] SeparableClosure F := IsSepClosed.lift
  let ιM : M →ₐ[F] SeparableClosure F := ιME.restrictScalars F
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  let : FiniteDimensional F ιM.fieldRange := Module.Finite.equiv ιM.equivFieldRange.toLinearEquiv
  have : Normal E ιME.fieldRange := ιME.equivFieldRange.transfer_normal.mp inferInstance
  have hnorm : ιM.fieldRange.fixingSubgroup.Normal := by
    refine ⟨fun g hg σ ↦ ?_⟩
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨y, rfl⟩
    let τ := σ⁻¹
    let τE : Gal(E/F) := ιE.restrictNormalHom τ
    let N0 : IntermediateField F (SeparableClosure F) := ιM.fieldRange.map τ.toAlgHom
    have hE_in_N0 : ∀ a : E, ιE a ∈ N0 := fun a ↦ by
      refine ⟨ιM (algebraMap E M (τE.symm a)), ⟨algebraMap E M (τE.symm a), rfl⟩, ?_⟩
      change τ (ιME (algebraMap E M (τE.symm a))) = ιE a
      rw [ιME.commutes]
      exact (ιE.restrictNormalHom_commutes τ (τE.symm a)).symm.trans
        (congrArg ιE (τE.apply_symm_apply a))
    let : Algebra E N0 :=
      (RingHom.mk ⟨⟨fun a ↦ ⟨ιE a, hE_in_N0 a⟩, Subtype.ext ιE.map_one⟩,
        fun a b ↦ Subtype.ext (ιE.map_mul a b)⟩
        (Subtype.ext ιE.map_zero) fun a b ↦ Subtype.ext (ιE.map_add a b)).toAlgebra
    let : FiniteDimensional F N0 :=
      Module.Finite.equiv (ιM.fieldRange.equivMap τ.toAlgHom).toLinearEquiv
    have : NumberField N0 := NumberField.of_module_finite F N0
    let eMN0 : M ≃+* N0 :=
      (ιM.equivFieldRange.trans (ιM.fieldRange.equivMap τ.toAlgHom)).toRingEquiv
    have hcomm : ∀ a : E, eMN0 (algebraMap E M a) = algebraMap E N0 (τE a) := fun a ↦ by
      apply Subtype.ext
      change τ (ιME (algebraMap E M a)) = ιE (τE a)
      rw [ιME.commutes]
      exact (ιE.restrictNormalHom_commutes τ a).symm
    obtain ⟨hgalN0, hurN0⟩ := isGalois_and_isUnramifiedAt_of_ringEquiv τE.toRingEquiv eMN0 hcomm
      hM.isUnramifiedAt
    have : IsAbelianGalois E N0 :=
      @isAbelianGalois_of_ringEquiv E E M N0 _ _ _ _ _ _ _ hgalN0 τE.toRingEquiv eMN0 hcomm
    have hcomp : (algebraMap E N0).comp τE.toRingEquiv.toRingHom =
        eMN0.toRingHom.comp (algebraMap E M) := RingHom.ext fun a ↦ (hcomm a).symm
    have hdeg_eq : Module.finrank E M = Module.finrank E N0 :=
      Algebra.finrank_eq_of_equiv_equiv τE.toRingEquiv eMN0 hcomp
    have hdegN0 : ∃ r : ℕ, Module.finrank E N0 = p ^ r :=
      ⟨padicValNat p (NumberField.classNumber E), hdeg_eq.symm.trans hM.finrank_eq⟩
    have hinfN0 : IsUnramifiedAtInfinitePlaces E N0 :=
      NumberField.isUnramifiedAtInfinitePlaces_of_ringEquiv τE.toRingEquiv eMN0 hcomp
    obtain ⟨jN0⟩ := nonempty_algHom_of_isPHilbertField p hM hdegN0 hurN0 hinfN0
    have : FiniteDimensional E M := Module.Finite.of_restrictScalars_finite ℚ E M
    have : FiniteDimensional ℚ N0 := FiniteDimensional.trans ℚ F N0
    have : FiniteDimensional E N0 := Module.Finite.of_restrictScalars_finite ℚ E N0
    let eN0M : N0 ≃ₐ[E] M := AlgEquiv.ofBijective jN0 ⟨jN0.injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := jN0.toLinearMap)
        hdeg_eq.symm).mp jN0.injective⟩
    let valEN0 : N0 →ₐ[E] SeparableClosure F := { N0.val with commutes' := fun _ ↦ rfl }
    let fRange : ιME.fieldRange →ₐ[E] SeparableClosure F :=
      valEN0.comp (eN0M.symm.toAlgHom.comp ιME.equivFieldRange.symm.toAlgHom)
    have hmem_range : τ (ιM y) ∈ ιM.fieldRange := by
      let z0 : ιME.fieldRange := ιME.equivFieldRange (eN0M (eMN0 y))
      have hz0 := AlgHom.restrictNormal_commutes fRange ιME.fieldRange z0
      have hf : fRange z0 = τ (ιM y) := by
        change valEN0 (eN0M.symm (ιME.equivFieldRange.symm
          (ιME.equivFieldRange (eN0M (eMN0 y))))) = τ (ιM y)
        rw [ιME.equivFieldRange.symm_apply_apply, eN0M.symm_apply_apply]
        rfl
      obtain ⟨u, hu⟩ := (fRange.restrictNormal ιME.fieldRange z0).2
      exact ⟨u, hu.trans (hz0.trans hf)⟩
    calc (σ * g * σ⁻¹) (ιM y) = σ (g (τ (ιM y))) := rfl
      _ = σ (τ (ιM y)) := by rw [hg (τ (ιM y)) hmem_range]
      _ = ιM y := σ.apply_symm_apply (ιM y)
  have : IsGalois F ιM.fieldRange := (InfiniteGalois.normal_iff_isGalois _).mp hnorm
  exact ⟨(ιM.equivFieldRange.transfer_galois).mpr inferInstance, hinfM⟩

private lemma exists_unramified_abelian_compositum_aux.{v} {E1 : Type*} {E2 S : Type v}
    {L1 : Type*} [Field E1] [NumberField E1] [Field E2] [NumberField E2] [Algebra E1 E2]
    [Field S] [Algebra E2 S] [IsSepClosed S] [Normal E2 S] [Algebra.IsSeparable E2 S]
    [Field L1] [NumberField L1] [Algebra E1 L1]
    [IsAbelianGalois E1 L1] [hinfL1 : IsUnramifiedAtInfinitePlaces E1 L1]
    (hurL1 : ∀ w : HeightOneSpectrum (𝓞 L1), Algebra.IsUnramifiedAt (𝓞 E1) w.asIdeal) :
    ∃ (M : Type v) (_ : Field M) (_ : NumberField M) (_ : Algebra E2 M)
      (_ : IsAbelianGalois E2 M) (_ : IsUnramifiedAtInfinitePlaces E2 M)
      (j : L1 →+* M),
      (∀ x : E1, j (algebraMap E1 L1 x) = algebraMap E2 M (algebraMap E1 E2 x)) ∧
      Module.finrank E2 M ∣ Module.finrank E1 L1 ∧
      ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 E2) w.asIdeal := by
  let : Algebra E1 S := ((algebraMap E2 S).comp (algebraMap E1 E2)).toAlgebra
  have : IsScalarTower E1 E2 S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsSeparable E1 S := Algebra.IsSeparable.trans E1 E2 S
  let ιL1 : L1 →ₐ[E1] S := IsSepClosed.lift
  have : FiniteDimensional E1 L1 := Module.Finite.of_restrictScalars_finite ℚ E1 L1
  let : FiniteDimensional E1 ιL1.fieldRange := Module.Finite.equiv ιL1.equivFieldRange.toLinearEquiv
  let E2_in : IntermediateField E1 S := (IsScalarTower.toAlgHom E1 E2 S).fieldRange
  have : FiniteDimensional E1 E2 := Module.Finite.of_restrictScalars_finite ℚ E1 E2
  let : FiniteDimensional E1 E2_in :=
    Module.Finite.equiv (IsScalarTower.toAlgHom E1 E2 S).equivFieldRange.toLinearEquiv
  let Comp1 : IntermediateField E1 S := ιL1.fieldRange ⊔ E2_in
  let Comp2 : IntermediateField E2 S :=
    { Comp1.toSubfield with
      algebraMap_mem' := fun x ↦ (le_sup_right : E2_in ≤ Comp1) ⟨x, rfl⟩ }
  have : FiniteDimensional E1 Comp1 := IntermediateField.finiteDimensional_sup _ _
  have : FiniteDimensional ℚ Comp1 := FiniteDimensional.trans ℚ E1 Comp1
  let eCompQ : Comp1 ≃ₐ[ℚ] Comp2 :=
    { toFun := fun z ↦ ⟨z.1, z.2⟩, invFun := fun z ↦ ⟨z.1, z.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have : FiniteDimensional ℚ Comp2 := Module.Finite.equiv eCompQ.toLinearEquiv
  have instNF : NumberField Comp2 := ⟨⟩
  have : FiniteDimensional E2 Comp2 := Module.Finite.of_restrictScalars_finite ℚ E2 Comp2
  let : Algebra E1 Comp2 := ((algebraMap E2 Comp2).comp (algebraMap E1 E2)).toAlgebra
  have : IsScalarTower E1 E2 Comp2 := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let jLC2 : L1 →ₐ[E1] Comp2 :=
    { toFun := fun y ↦ ⟨ιL1 y, (le_sup_left : ιL1.fieldRange ≤ Comp1) ⟨y, rfl⟩⟩
      map_one' := Subtype.ext ιL1.map_one, map_mul' := fun a b ↦ Subtype.ext (ιL1.map_mul a b)
      map_zero' := Subtype.ext ιL1.map_zero, map_add' := fun a b ↦ Subtype.ext (ιL1.map_add a b)
      commutes' := fun e ↦ Subtype.ext (ιL1.commutes e) }
  have : IsGalois E2 S := { to_isSeparable := inferInstance, to_normal := inferInstance }
  let resS : Gal(S/E2) →* Gal(L1/E1) :=
    ιL1.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom E1)
  have hfixC : Comp2.fixingSubgroup = resS.ker := by
    ext σ
    have hcomp_iff : σ ∈ Comp2.fixingSubgroup ↔ σ.restrictScalars E1 ∈ Comp1.fixingSubgroup :=
      Iff.rfl
    rw [hcomp_iff, IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf,
      IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff,
      MonoidHom.mem_ker]
    change ((∀ x ∈ ιL1.fieldRange, (σ.restrictScalars E1) x = x) ∧
      ∀ x ∈ E2_in, (σ.restrictScalars E1) x = x) ↔
      ιL1.restrictNormalHom (σ.restrictScalars E1) = 1
    rw [ιL1.restrictNormalHom_eq_iff]
    exact ⟨fun ⟨hL, _⟩ y ↦ hL (ιL1 y) ⟨y, rfl⟩,
      fun hL ↦ ⟨fun _ ⟨y, hy⟩ ↦ hy ▸ hL y, fun _ ⟨x, hx⟩ ↦ hx ▸ σ.commutes x⟩⟩
  have : IsGalois E2 Comp2 :=
    (InfiniteGalois.normal_iff_isGalois Comp2).mp (hfixC ▸ resS.normal_ker)
  let resC : Gal(Comp2/E2) →* Gal(L1/E1) :=
    jLC2.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom E1)
  have hresC_inj : Function.Injective resC := (injective_iff_map_eq_one resC).mpr fun g hg ↦ by
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective S g
    have hσ_ker : σ ∈ resS.ker := (ιL1.restrictNormalHom_eq_iff).mpr fun y ↦
      (AlgEquiv.restrictNormal_commutes σ Comp2 (jLC2 y)).symm.trans
        (congrArg Comp2.val ((jLC2.restrictNormalHom_eq_iff.mp hg) y))
    rw [← hfixC, IntermediateField.mem_fixingSubgroup_iff] at hσ_ker
    exact AlgEquiv.ext fun z ↦ Subtype.ext
      ((AlgEquiv.restrictNormal_commutes σ Comp2 z).trans (hσ_ker z.1 z.2))
  have instAb : IsAbelianGalois E2 Comp2 :=
    { toIsGalois := inferInstance
      is_comm := ⟨fun a b ↦ hresC_inj (by rw [map_mul, map_mul, IsMulCommutative.is_comm.comm])⟩ }
  have hdvd : Module.finrank E2 Comp2 ∣ Module.finrank E1 L1 := by
    rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
    exact Subgroup.card_dvd_of_injective resC hresC_inj
  let : Algebra L1 Comp2 := jLC2.toRingHom.toAlgebra
  have : IsScalarTower E1 L1 Comp2 := IsScalarTower.of_algebraMap_eq fun e ↦ (jLC2.commutes e).symm
  have hurC (w : HeightOneSpectrum (𝓞 Comp2)) : Algebra.IsUnramifiedAt (𝓞 E2) w.asIdeal := by
    have : w.asIdeal.IsMaximal := w.isMaximal
    have : Module.Finite (𝓞 E2) (𝓞 Comp2) := Module.Finite.of_restrictScalars_finite ℤ _ _
    have : IsGaloisGroup Gal(Comp2/E2) (𝓞 E2) (𝓞 Comp2) :=
      IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ E2 Comp2 _ _
    have : Module.Finite (𝓞 E1) (𝓞 L1) := Module.Finite.of_restrictScalars_finite ℤ _ _
    have : IsGaloisGroup Gal(L1/E1) (𝓞 E1) (𝓞 L1) :=
      IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ E1 L1 _ _
    rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(Comp2/E2)) w.asIdeal,
      Subgroup.eq_bot_iff_forall]
    intro g hg
    let vL : HeightOneSpectrum (𝓞 L1) := w.under (𝓞 L1)
    have : vL.asIdeal.IsMaximal := vL.isMaximal
    have hvL_I : vL.asIdeal.inertia Gal(L1/E1) = ⊥ :=
      (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal vL.asIdeal).mp (hurL1 vL)
    have hmem_I : resC g ∈ vL.asIdeal.inertia Gal(L1/E1) := Ideal.mem_inertia.mpr fun y ↦ by
      change algebraMap (𝓞 L1) (𝓞 Comp2) (resC g • y - y) ∈ w.asIdeal
      have hsm : algebraMap (𝓞 L1) (𝓞 Comp2) (resC g • y) = g • algebraMap (𝓞 L1) (𝓞 Comp2) y :=
        RingOfIntegers.coe_injective (jLC2.restrictNormalHom_commutes (g.restrictScalars E1) y)
      rw [map_sub, hsm]
      exact (Ideal.mem_inertia.mp hg) (algebraMap (𝓞 L1) (𝓞 Comp2) y)
    rw [hvL_I, Subgroup.mem_bot] at hmem_I
    exact hresC_inj (hmem_I.trans (map_one resC).symm)
  have hinfC2 : IsUnramifiedAtInfinitePlaces E2 Comp2 := ⟨fun w ↦ by
    rw [InfinitePlace.isUnramified_iff]
    by_cases hvE : (w.comap (algebraMap E2 Comp2)).IsReal
    · left
      have hv1 : ((w.comap (algebraMap E2 Comp2)).comap (algebraMap E1 E2)).IsReal :=
        hvE.comap (algebraMap E1 E2)
      have hwL_c : (w.comap (algebraMap L1 Comp2)).comap (algebraMap E1 L1) =
          (w.comap (algebraMap E2 Comp2)).comap (algebraMap E1 E2) := by
        rw [← InfinitePlace.comap_comp, ← InfinitePlace.comap_comp,
          ← IsScalarTower.algebraMap_eq E1 L1 Comp2, ← IsScalarTower.algebraMap_eq E1 E2 Comp2]
      have hwL_r : (w.comap (algebraMap L1 Comp2)).IsReal :=
        (InfinitePlace.isUnramified_iff.mp (hinfL1.1 (w.comap (algebraMap L1 Comp2)))).resolve_right
          fun hc ↦ InfinitePlace.not_isReal_iff_isComplex.mpr (hwL_c ▸ hc) hv1
      have hφE : ComplexEmbedding.IsReal (w.embedding.comp (algebraMap E2 Comp2)) := by
        rwa [← InfinitePlace.isReal_mk_iff, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
      have hφL : ComplexEmbedding.IsReal (w.embedding.comp (algebraMap L1 Comp2)) := by
        rwa [← InfinitePlace.isReal_mk_iff, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
      let RSub : Subfield Comp2 :=
        Subfield.comap w.embedding (RingHom.fieldRange Complex.ofRealHom)
      let RInt : IntermediateField E1 S :=
        (RSub.map Comp2.val.toRingHom).toIntermediateField fun e1 ↦
          ⟨algebraMap E1 Comp2 e1, ⟨(w.embedding (algebraMap E1 Comp2 e1)).re, by
            rw [IsScalarTower.algebraMap_apply E1 E2 Comp2]
            exact Complex.conj_eq_iff_re.mp
              (RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hφE) (algebraMap E1 E2 e1))⟩,
            rfl⟩
      have hComp_le : Comp1 ≤ RInt := sup_le
        (fun _ ⟨y, hy⟩ ↦ hy ▸ ⟨jLC2 y, ⟨(w.embedding (jLC2 y)).re,
          Complex.conj_eq_iff_re.mp (RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hφL) y)⟩,
          rfl⟩)
        (fun _ ⟨e2, he2⟩ ↦ he2 ▸ ⟨algebraMap E2 Comp2 e2,
          ⟨(w.embedding (algebraMap E2 Comp2 e2)).re,
            Complex.conj_eq_iff_re.mp (RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hφE) e2)⟩,
          rfl⟩)
      rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
      refine RingHom.ext fun x ↦ ?_
      obtain ⟨z, ⟨r, hr⟩, hzx⟩ := hComp_le x.2
      rw [← (Subtype.ext hzx : z = x)]
      change starRingEnd ℂ (w.embedding z) = w.embedding z
      exact hr ▸ Complex.conj_ofReal r
    · exact .inr (InfinitePlace.not_isReal_iff_isComplex.mp hvE)⟩
  exact ⟨Comp2, inferInstance, instNF, inferInstance, instAb, hinfC2, jLC2.toRingHom,
    fun x ↦ jLC2.commutes x, hdvd, hurC⟩

/-- **Unramified abelian base-change compositum.** -/
theorem exists_unramified_abelian_compositum.{v} {E1 : Type*} {E2 : Type v} {L1 : Type*}
    [Field E1] [NumberField E1] [Field E2] [NumberField E2] [Algebra E1 E2] [Field L1]
    [NumberField L1] [Algebra E1 L1] [IsAbelianGalois E1 L1] [IsUnramifiedAtInfinitePlaces E1 L1]
    (hurL1 : ∀ w : HeightOneSpectrum (𝓞 L1), Algebra.IsUnramifiedAt (𝓞 E1) w.asIdeal) :
    ∃ (M : Type v) (_ : Field M) (_ : NumberField M) (_ : Algebra E2 M)
      (_ : IsAbelianGalois E2 M) (_ : IsUnramifiedAtInfinitePlaces E2 M) (j : L1 →+* M),
      (∀ x : E1, j (algebraMap E1 L1 x) = algebraMap E2 M (algebraMap E1 E2 x)) ∧
      Module.finrank E2 M ∣ Module.finrank E1 L1 ∧
      ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 E2) w.asIdeal :=
  exists_unramified_abelian_compositum_aux (S := SeparableClosure E2) hurL1

private lemma exists_lift_of_isPHilbertField (p : ℕ) [hp : Fact p.Prime] {E1 E2 L1 L2 : Type*}
    [Field E1] [NumberField E1] [Field E2] [NumberField E2] [Algebra E1 E2] [Field L1]
    [NumberField L1] [Algebra E1 L1] [IsAbelianGalois E1 L1] [IsUnramifiedAtInfinitePlaces E1 L1]
    [Field L2] [NumberField L2] [Algebra E2 L2] [IsAbelianGalois E2 L2]
    [IsUnramifiedAtInfinitePlaces E2 L2] {artin1 : pPrimaryClassSubgroup p E1 ≃* Gal(L1/E1)}
    {artin2 : pPrimaryClassSubgroup p E2 ≃* Gal(L2/E2)} (hL1 : IsPHilbertField p E1 L1 artin1)
    (hL2 : IsPHilbertField p E2 L2 artin2) :
    ∃ j : L1 →+* L2, ∀ x : E1, j (algebraMap E1 L1 x) = algebraMap E2 L2 (algebraMap E1 E2 x) := by
  obtain ⟨M, _, _, _, _, hinfM, j1, hj1, hdvd, hurM⟩ :=
    exists_unramified_abelian_compositum (E2 := E2) hL1.isUnramifiedAt
  rw [hL1.finrank_eq] at hdvd
  rcases (Nat.dvd_prime_pow hp.out).mp hdvd with ⟨r, _, hr⟩
  obtain ⟨j2⟩ := nonempty_algHom_of_isPHilbertField p hL2 ⟨r, hr⟩ hurM hinfM
  exact ⟨j2.toRingHom.comp j1, fun x ↦ (congrArg j2 (hj1 x)).trans (j2.commutes _)⟩

private lemma artin_apply_lift_eq_relNorm (p : ℕ) [Fact p.Prime] {E1 E2 L1 L2 : Type*}
    [Field E1] [NumberField E1] [Field E2] [NumberField E2] [Algebra E1 E2]
    [Module.Finite (𝓞 E1) (𝓞 E2)] [Field L1] [NumberField L1] [Algebra E1 L1]
    [IsAbelianGalois E1 L1] [IsUnramifiedAtInfinitePlaces E1 L1] [Field L2] [NumberField L2]
    [Algebra E2 L2] [IsAbelianGalois E2 L2] [IsUnramifiedAtInfinitePlaces E2 L2]
    {artin1 : pPrimaryClassSubgroup p E1 ≃* Gal(L1/E1)}
    {artin2 : pPrimaryClassSubgroup p E2 ≃* Gal(L2/E2)} (hL1 : IsPHilbertField p E1 L1 artin1)
    (hL2 : IsPHilbertField p E2 L2 artin2) (j : L1 →+* L2)
    (hj : ∀ x : E1, j (algebraMap E1 L1 x) = algebraMap E2 L2 (algebraMap E1 E2 x))
    (c : pPrimaryClassSubgroup p E2) (y : L1) :
    artin2 c (j y) = j (artin1 (classGroupRelNormPPrimary p c) y) := by
  let : Algebra E1 L2 := ((algebraMap E2 L2).comp (algebraMap E1 E2)).toAlgebra
  have : IsScalarTower E1 E2 L2 := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let jAlg : L1 →ₐ[E1] L2 := { j with commutes' := hj }
  let : Algebra L1 L2 := jAlg.toRingHom.toAlgebra
  have : IsScalarTower E1 L1 L2 := IsScalarTower.of_algebraMap_eq fun e ↦ (jAlg.commutes e).symm
  let artinHom1 : ClassGroup (𝓞 E1) →* Gal(L1/E1) :=
    artin1.toMonoidHom.comp (pPrimaryClassProj p E1)
  let artinHom2 : ClassGroup (𝓞 E2) →* Gal(L2/E2) :=
    artin2.toMonoidHom.comp (pPrimaryClassProj p E2)
  let lhs : ClassGroup (𝓞 E2) →* Gal(L1/E1) :=
    (jAlg.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom E1)).comp artinHom2
  let rhs : ClassGroup (𝓞 E2) →* Gal(L1/E1) :=
    artinHom1.comp (ClassGroup.relNorm (𝓞 E1))
  have hgen : Subgroup.closure (Set.range
      (HeightOneSpectrum.classGroupMk : HeightOneSpectrum (𝓞 E2) → ClassGroup (𝓞 E2))) = ⊤ := by
    obtain ⟨T, _, hT⟩ := ClassGroup.exists_finite_closure_classGroupMk_image_eq_top (R := 𝓞 E2)
    exact top_unique (hT ▸ Subgroup.closure_mono (Set.image_subset_range _ T))
  have hsub : Set.range (HeightOneSpectrum.classGroupMk (R := 𝓞 E2)) ⊆
      (lhs.eqLocus rhs : Set (ClassGroup (𝓞 E2))) := by
    rintro _ ⟨P, rfl⟩
    let p1 : HeightOneSpectrum (𝓞 E1) := P.under (𝓞 E1)
    have : P.asIdeal.LiesOver p1.asIdeal := Ideal.LiesOver.mk rfl
    obtain ⟨Q2, hQ2_p, hQ2_o⟩ := (inferInstance : Nonempty (P.asIdeal.primesOver (𝓞 L2)))
    have : Q2.IsPrime := hQ2_p
    have : Q2.LiesOver P.asIdeal := hQ2_o
    let Q1 : Ideal (𝓞 L1) := Q2.under (𝓞 L1)
    have : Q2.LiesOver Q1 := Ideal.LiesOver.mk rfl
    have : Q1.LiesOver p1.asIdeal := by
      refine ⟨?_⟩
      change P.asIdeal.comap (algebraMap (𝓞 E1) (𝓞 E2)) =
        (Q2.comap (algebraMap (𝓞 L1) (𝓞 L2))).comap (algebraMap (𝓞 E1) (𝓞 L1))
      have hsc : IsScalarTower (𝓞 E1) (𝓞 E2) (𝓞 L2) :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ RingOfIntegers.coe_injective rfl
      have hsc2 : IsScalarTower (𝓞 E1) (𝓞 L1) (𝓞 L2) :=
        IsScalarTower.of_algebraMap_eq fun r ↦ RingOfIntegers.coe_injective (hj (r : E1)).symm
      rw [Q2.over_def P.asIdeal, Ideal.comap_comap, Ideal.comap_comap,
        ← IsScalarTower.algebraMap_eq (𝓞 E1) (𝓞 E2) (𝓞 L2),
        IsScalarTower.algebraMap_eq (𝓞 E1) (𝓞 L1) (𝓞 L2)]
    let f := P.asIdeal.inertiaDeg (𝓞 E1)
    have hrel : ClassGroup.relNorm (𝓞 E1) P.classGroupMk = p1.classGroupMk ^ f := by
      rw [P.classGroupMk_eq_mk0, ClassGroup.relNorm_mk0, p1.classGroupMk_eq_mk0, ← map_pow]
      refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
      rw [Ideal.coe_relNorm0, SubmonoidClass.coe_pow]
      exact Ideal.relNorm_eq_pow_of_isMaximal P.asIdeal p1.asIdeal
    let : Field (𝓞 E1 ⧸ p1.asIdeal) := Ideal.Quotient.field p1.asIdeal
    let : Field (𝓞 E2 ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
    let bRes := Module.finBasis (𝓞 E1 ⧸ p1.asIdeal) (𝓞 E2 ⧸ P.asIdeal)
    have hcard_q : Nat.card (𝓞 E2 ⧸ P.asIdeal) = Nat.card (𝓞 E1 ⧸ p1.asIdeal) ^ f := by
      dsimp only [f]
      rw [Ideal.inertiaDeg_eq_of_isMaximal p1.asIdeal P.asIdeal,
        Nat.card_congr bRes.equivFun.toEquiv, Nat.card_fun, Nat.card_fin]
    have hfrob2 := hL2.isArithFrobAt P Q2
    have hfrob1 := hL1.isArithFrobAt p1 Q1
    let σ1 := artinHom1 p1.classGroupMk
    let q1 := Nat.card (𝓞 E1 ⧸ p1.asIdeal)
    have hpow_frob : ∀ x : 𝓞 L1,
        Ideal.Quotient.mk Q1 ((σ1 ^ f) • x) = (Ideal.Quotient.mk Q1 x) ^ (q1 ^ f) := fun x ↦ by
      have h1 := hfrob1.mk_pow_smul f x
      rwa [← Q1.over_def p1.asIdeal] at h1
    have hlhs_frob : ∀ x : 𝓞 L1,
        Ideal.Quotient.mk Q1 ((lhs P.classGroupMk) • x) =
          (Ideal.Quotient.mk Q1 x) ^ (q1 ^ f) := fun x ↦ by
      have hmem2 := hfrob2 (algebraMap (𝓞 L1) (𝓞 L2) x)
      rw [← Q2.over_def P.asIdeal, hcard_q] at hmem2
      have hsm : algebraMap (𝓞 L1) (𝓞 L2) ((lhs P.classGroupMk) • x) =
          (artinHom2 P.classGroupMk) • algebraMap (𝓞 L1) (𝓞 L2) x :=
        RingOfIntegers.coe_injective (jAlg.restrictNormalHom_commutes
          ((artinHom2 P.classGroupMk).restrictScalars E1) (x : L1))
      apply Ideal.Quotient.eq.mpr
      rw [Q2.over_def Q1, Ideal.mem_comap, map_sub, map_pow, hsm]
      exact hmem2
    have : Q1.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
      (Ideal.ne_bot_of_liesOver_of_ne_bot p1.ne_bot Q1) inferInstance
    let : Field (𝓞 L1 ⧸ Q1) := Ideal.Quotient.field Q1
    have : Module.Finite (𝓞 E1) (𝓞 L1) := Module.Finite.of_restrictScalars_finite ℤ _ _
    have : IsGaloisGroup Gal(L1/E1) (𝓞 E1) (𝓞 L1) :=
      IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ E1 L1 _ _
    have hI1 : Q1.inertia Gal(L1/E1) = ⊥ :=
      (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal Q1).mp
        (hL1.isUnramifiedAt ⟨Q1, inferInstance,
          Ideal.ne_bot_of_liesOver_of_ne_bot p1.ne_bot Q1⟩)
    have hdiff_in_I : (σ1 ^ f)⁻¹ * lhs P.classGroupMk ∈ Q1.inertia Gal(L1/E1) := by
      rw [Ideal.mem_inertia]
      intro x
      have hsub_mem : (lhs P.classGroupMk) • x - (σ1 ^ f) • x ∈ Q1 :=
        Ideal.Quotient.eq.mp ((hlhs_frob x).trans (hpow_frob x).symm)
      have hinv_sm : (σ1 ^ f)⁻¹ • ((lhs P.classGroupMk) • x - (σ1 ^ f) • x) ∈ Q1 := by
        have hz0 := Ideal.Quotient.eq_zero_iff_mem.mpr hsub_mem
        have h1 := hpow_frob ((σ1 ^ f)⁻¹ • ((lhs P.classGroupMk) • x - (σ1 ^ f) • x))
        rw [smul_inv_smul, hz0] at h1
        exact Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero h1.symm)
      rwa [smul_sub, inv_smul_smul, ← mul_smul] at hinv_sm
    rw [hI1, Subgroup.mem_bot, inv_mul_eq_one] at hdiff_in_I
    change lhs P.classGroupMk = artinHom1 (ClassGroup.relNorm (𝓞 E1) P.classGroupMk)
    rw [← hdiff_in_I, hrel, map_pow]
  have heq_c : lhs c.1 = rhs c.1 :=
    (hgen ▸ (Subgroup.closure_le (K := lhs.eqLocus rhs)).mpr hsub) (Subgroup.mem_top c.1)
  have h1 : lhs c.1 = jAlg.restrictNormalHom (AlgEquiv.restrictScalarsHom E1 (artin2 c)) := by
    change jAlg.restrictNormalHom (AlgEquiv.restrictScalarsHom E1
      (artin2 (pPrimaryClassProj p E2 c.1))) = _
    rw [pPrimaryClassProj_coe]
  have h2 : rhs c.1 = artin1 (classGroupRelNormPPrimary p c) := by
    change artin1 (pPrimaryClassProj p E1 (ClassGroup.relNorm (𝓞 E1) c.1)) = _
    congr 1
    apply Subtype.ext
    rw [pPrimaryClassProj_commutes_monoidHom p (ClassGroup.relNorm (𝓞 E1)) c.1,
      pPrimaryClassProj_coe, classGroupRelNormPPrimary_coe]
  have hcomm := jAlg.restrictNormalHom_commutes ((artin2 c).restrictScalars E1) y
  exact hcomm.symm.trans (congrArg (fun g : Gal(L1/E1) ↦ j (g y)) (h1.symm.trans (heq_c.trans h2)))

private lemma conj_artin_eq_galAct (p : ℕ) [Fact p.Prime] {F E L : Type*} [Field F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [Field L]
    [NumberField L] [Algebra E L] [IsAbelianGalois E L] [IsUnramifiedAtInfinitePlaces E L]
    [Algebra F L] [IsScalarTower F E L]
    {artin : pPrimaryClassSubgroup p E ≃* Gal(L/E)} (hL : IsPHilbertField p E L artin)
    (τ : Gal(L/F)) (c : pPrimaryClassSubgroup p E) :
    τ * (artin c).restrictScalars F * τ⁻¹ =
      (artin (classGroupGalAct (AlgEquiv.restrictNormalHom E τ) c)).restrictScalars F := by
  let γ : Gal(E/F) := AlgEquiv.restrictNormalHom E τ
  let conjE : Gal(L/E) →* Gal(L/E) :=
    { toFun := fun σ ↦
        { toRingEquiv := (τ * σ.restrictScalars F * τ⁻¹).toRingEquiv
          commutes' := fun a ↦ by
            have h1 := AlgEquiv.restrictNormal_commutes τ⁻¹ E a
            change τ (σ (τ.symm (algebraMap E L a))) = algebraMap E L a
            change algebraMap E L ((AlgEquiv.restrictNormal τ⁻¹ E) a) =
              τ.symm (algebraMap E L a) at h1
            rw [← h1, σ.commutes, h1, τ.apply_symm_apply] }
      map_one' := AlgEquiv.ext fun x ↦ τ.apply_symm_apply x
      map_mul' := fun σ1 σ2 ↦ AlgEquiv.ext fun x ↦ by
        change τ (σ1 (σ2 (τ.symm x))) = τ (σ1 (τ.symm (τ (σ2 (τ.symm x)))))
        rw [τ.symm_apply_apply] }
  let artinHom : ClassGroup (𝓞 E) →* Gal(L/E) := artin.toMonoidHom.comp (pPrimaryClassProj p E)
  let lhs : ClassGroup (𝓞 E) →* Gal(L/E) := conjE.comp artinHom
  let rhs : ClassGroup (𝓞 E) →* Gal(L/E) :=
    artinHom.comp γ.toRingEquiv.classGroupEquiv.toMonoidHom
  have hgen : Subgroup.closure (Set.range (HeightOneSpectrum.classGroupMk (R := 𝓞 E))) = ⊤ :=
    let ⟨T, _, hT⟩ := ClassGroup.exists_finite_closure_classGroupMk_image_eq_top (R := 𝓞 E)
    top_unique (hT ▸ Subgroup.closure_mono (Set.image_subset_range _ T))
  have hsub : Set.range (HeightOneSpectrum.classGroupMk (R := 𝓞 E)) ⊆
      (lhs.eqLocus rhs : Set (ClassGroup (𝓞 E))) := by
    rintro _ ⟨P, rfl⟩
    let fOE : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv γ.toRingEquiv
    let fOL : 𝓞 L ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv τ.toRingEquiv
    let P' : HeightOneSpectrum (𝓞 E) :=
      ⟨P.asIdeal.map fOE.toRingHom, Ideal.map_isPrime_of_equiv fOE,
        (Ideal.map_eq_bot_iff_of_injective fOE.injective).not.mpr P.ne_bot⟩
    obtain ⟨Q0, hQ0_p, hQ0_o⟩ := (inferInstance : Nonempty (P.asIdeal.primesOver (𝓞 L)))
    have : Q0.IsPrime := hQ0_p
    have : Q0.LiesOver P.asIdeal := hQ0_o
    let Q : Ideal (𝓞 L) := Q0.map fOL.toRingHom
    have : Q.IsPrime := Ideal.map_isPrime_of_equiv fOL
    have hQ_ne : Q ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective fOL.injective).not.mpr
      (Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q0)
    have : Q.LiesOver P'.asIdeal := ⟨Ideal.ext fun r ↦ by
      obtain ⟨r0, rfl⟩ := fOE.surjective r
      have hf_comm : algebraMap (𝓞 E) (𝓞 L) (fOE r0) = fOL (algebraMap (𝓞 E) (𝓞 L) r0) :=
        RingOfIntegers.coe_injective (AlgEquiv.restrictNormal_commutes τ E (r0 : E))
      change fOE r0 ∈ P.asIdeal.map fOE.toRingHom ↔
        algebraMap (𝓞 E) (𝓞 L) (fOE r0) ∈ Q0.map fOL.toRingHom
      rw [hf_comm, Ideal.mem_map_iff_of_surjective fOE.toRingHom fOE.surjective,
        Ideal.mem_map_iff_of_surjective fOL.toRingHom fOL.surjective]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, heq⟩
        have hr0 : r0 ∈ P.asIdeal := fOE.injective heq ▸ hx
        rw [Q0.over_def P.asIdeal] at hr0
        exact ⟨algebraMap (𝓞 E) (𝓞 L) r0, Ideal.mem_comap.mp hr0, rfl⟩
      · rintro ⟨z, hz, heq⟩
        have hr0 : r0 ∈ Q0.under (𝓞 E) := Ideal.mem_comap.mpr (fOL.injective heq ▸ hz)
        rw [← Q0.over_def P.asIdeal] at hr0
        exact ⟨r0, hr0, rfl⟩⟩
    have : Algebra.IsUnramifiedAt (𝓞 E) Q := hL.isUnramifiedAt ⟨Q, inferInstance, hQ_ne⟩
    have hcard_eq : Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) = Nat.card (𝓞 E ⧸ Q0.under (𝓞 E)) := by
      rw [← Q.over_def P'.asIdeal, ← Q0.over_def P.asIdeal]
      exact (Nat.card_congr (Ideal.quotientEquiv P.asIdeal P'.asIdeal fOE rfl).toEquiv).symm
    have hfrob_lhs : IsArithFrobAt (𝓞 E) (lhs P.classGroupMk) Q := fun z ↦ by
      obtain ⟨y, rfl⟩ := fOL.surjective z
      have hsm : (lhs P.classGroupMk) • (fOL y) = fOL ((artinHom P.classGroupMk) • y) :=
        RingOfIntegers.coe_injective (congrArg (fun x : L ↦ τ (artinHom P.classGroupMk x))
          (τ.symm_apply_apply (y : L)))
      rw [MulSemiringAction.toAlgHom_apply, hsm, ← map_pow, ← map_sub, hcard_eq]
      exact Ideal.mem_map_of_mem fOL.toRingHom (hL.isArithFrobAt P Q0 y)
    have hfrob_rhs : IsArithFrobAt (𝓞 E) (rhs P.classGroupMk) Q := by
      have hP' : γ.toRingEquiv.classGroupEquiv P.classGroupMk = P'.classGroupMk := by
        rw [P.classGroupMk_eq_mk0, RingEquiv.classGroupEquiv_mk0, P'.classGroupMk_eq_mk0]
        exact congrArg ClassGroup.mk0 (Subtype.ext rfl)
      change IsArithFrobAt (𝓞 E) (artinHom (γ.toRingEquiv.classGroupEquiv P.classGroupMk)) Q
      exact hP' ▸ hL.isArithFrobAt P' Q
    exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt hfrob_lhs hfrob_rhs
  have heq_c : lhs c.1 = rhs c.1 :=
    (hgen ▸ (Subgroup.closure_le (K := lhs.eqLocus rhs)).mpr hsub) (Subgroup.mem_top c.1)
  have h1 : lhs c.1 = conjE (artin c) := by
    change conjE (artin (pPrimaryClassProj p E c.1)) = _
    rw [pPrimaryClassProj_coe]
  have h2 : rhs c.1 = artin (classGroupGalAct γ c) := by
    change artin (pPrimaryClassProj p E (γ.toRingEquiv.classGroupEquiv c.1)) = _
    congr 1
    apply Subtype.ext
    change (pPrimaryClassProj p E (γ.toRingEquiv.classGroupEquiv.toMonoidHom c.1)).1 =
      (classGroupGalAct γ c).1
    rw [pPrimaryClassProj_commutes_monoidHom p γ.toRingEquiv.classGroupEquiv.toMonoidHom c.1,
      pPrimaryClassProj_coe, classGroupGalAct_coe]
    rfl
  exact congrArg (AlgEquiv.restrictScalars F) (h1.symm.trans (heq_c.trans h2))

end PHilbertReciprocity

/-! ### 2. Relative Norm Surjectivity, $\nu_{p, 0, k}(X)$-Kernel, and Uniform Rank -/

section TotallyRamifiedNormKernel

private lemma inf_eq_bot_of_totallyRamified (p : ℕ) [Fact p.Prime]
    {Fk Fm Lm Lk : Type*} [Field Fk] [NumberField Fk] [Field Fm] [NumberField Fm]
    [Field Lm] [NumberField Lm] [Field Lk] [NumberField Lk]
    [Algebra Fk Fm] [Algebra Fm Lm] [Algebra Fk Lm] [IsScalarTower Fk Fm Lm]
    [IsGalois Fk Fm] [IsGalois Fk Lm] [IsAbelianGalois Fm Lm] [IsUnramifiedAtInfinitePlaces Fm Lm]
    [Algebra Fk Lk] [IsAbelianGalois Fk Lk] [IsUnramifiedAtInfinitePlaces Fk Lk]
    {artin_k : pPrimaryClassSubgroup p Fk ≃* Gal(Lk/Fk)} (hLk : IsPHilbertField p Fk Lk artin_k)
    {artin_m : pPrimaryClassSubgroup p Fm ≃* Gal(Lm/Fm)} (hLm : IsPHilbertField p Fm Lm artin_m)
    (jAlg : Lk →ₐ[Fk] Lm) (wFm : HeightOneSpectrum (𝓞 Fm))
    (hram : wFm.asIdeal.ramificationIdx (𝓞 Fk) = Module.finrank Fk Fm) :
    jAlg.fieldRange ⊓ (IsScalarTower.toAlgHom Fk Fm Lm).fieldRange = ⊥ := by
  let K' : IntermediateField Fk Lm := jAlg.fieldRange
  let E' : IntermediateField Fk Lm := (IsScalarTower.toAlgHom Fk Fm Lm).fieldRange
  have : IsGalois Fk K' := jAlg.equivFieldRange.transfer_galois.mp inferInstance
  let eE' : Fm ≃ₐ[Fk] E' := (IsScalarTower.toAlgHom Fk Fm Lm).equivFieldRange
  have : IsGalois Fk E' := eE'.transfer_galois.mp inferInstance
  obtain ⟨Q0, hQ0_p, hQ0_o⟩ := (inferInstance : Nonempty (wFm.asIdeal.primesOver (𝓞 Lm)))
  have : Q0.IsPrime := hQ0_p
  have : Q0.LiesOver wFm.asIdeal := hQ0_o
  let Q : HeightOneSpectrum (𝓞 Lm) :=
    ⟨Q0, hQ0_p, Ideal.ne_bot_of_liesOver_of_ne_bot wFm.ne_bot Q0⟩
  have hI_le_K' : Q.asIdeal.inertia Gal(Lm/Fk) ≤ K'.fixingSubgroup := by
    rw [← isUnramifiedAt_under_iff_inertia_le_fixingSubgroup K' Q]
    let wK' := Q.under (𝓞 K')
    let fOK' : 𝓞 Lk ≃ₐ[𝓞 Fk] 𝓞 K' := NumberField.RingOfIntegers.mapAlgEquiv jAlg.equivFieldRange
    let wLk : HeightOneSpectrum (𝓞 Lk) :=
      ⟨wK'.asIdeal.comap fOK'.toRingHom, Ideal.comap_isPrime fOK'.toRingHom wK'.asIdeal,
        (Ideal.comap_mapRingEquiv_eq_bot_iff wK'.asIdeal
          jAlg.equivFieldRange.toRingEquiv).not.mpr wK'.ne_bot⟩
    exact (fOK'.isUnramifiedAt_iff_of_eq_comap rfl).mp (hLk.isUnramifiedAt wLk)
  have : Q.asIdeal.IsMaximal := Q.isMaximal
  have : Module.Finite (𝓞 Fm) (𝓞 Lm) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : IsGaloisGroup Gal(Lm/Fm) (𝓞 Fm) (𝓞 Lm) :=
    IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ Fm Lm _ _
  have : Module.Finite (𝓞 Fk) (𝓞 Lm) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : IsGaloisGroup Gal(Lm/Fk) (𝓞 Fk) (𝓞 Lm) :=
    IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ Fk Lm _ _
  have hdisj_IE : Q.asIdeal.inertia Gal(Lm/Fk) ⊓ E'.fixingSubgroup = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    rintro g ⟨hgI, hgE⟩
    have hgE' := (IntermediateField.mem_fixingSubgroup_iff E' g).mp hgE
    let σ : Gal(Lm/Fm) := { g with commutes' := fun x ↦ hgE' (algebraMap Fm Lm x) ⟨x, rfl⟩ }
    have hσI : σ ∈ Q.asIdeal.inertia Gal(Lm/Fm) :=
      Ideal.mem_inertia.mpr fun x ↦ Ideal.mem_inertia.mp hgI x
    rw [(Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal Q.asIdeal).mp
      (hLm.isUnramifiedAt Q), Subgroup.mem_bot] at hσI
    exact AlgEquiv.ext fun z ↦ congrArg (fun f : Gal(Lm/Fm) ↦ f z) hσI
  have : Module.Finite (𝓞 Fk) (𝓞 Fm) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Algebra.IsUnramifiedAt (𝓞 Fm) Q.asIdeal := hLm.isUnramifiedAt Q
  let : Field (𝓞 Fk ⧸ Q.asIdeal.under (𝓞 Fk)) := Ideal.Quotient.field _
  have : Finite (𝓞 Fk ⧸ Q.asIdeal.under (𝓞 Fk)) :=
    Ring.HasFiniteQuotients.finiteQuotient (Q.under (𝓞 Fk)).ne_bot
  let : Field (𝓞 Lm ⧸ Q.asIdeal) := Ideal.Quotient.field _
  have hcard_I : Nat.card (Q.asIdeal.inertia Gal(Lm/Fk)) = Module.finrank Fk Fm := by
    rw [Ideal.card_inertia_eq_ramificationIdx_of_isSeparable (R := 𝓞 Fk) (G := Gal(Lm/Fk)),
      Ideal.ramificationIdx_tower (R := 𝓞 Fk) wFm.asIdeal Q.asIdeal,
      Ideal.ramificationIdx_eq_one Q.asIdeal (𝓞 Fm), mul_one, hram]
  let qHom : Gal(Lm/Fk) →* Gal(E'/Fk) := AlgEquiv.restrictNormalHom E'
  have hker_q : qHom.ker = E'.fixingSubgroup := by
    ext g
    rw [MonoidHom.mem_ker, AlgEquiv.restrictNormalHom_apply_eq_restrictNormal,
      AlgEquiv.restrictNormal_eq_one_iff, ← IntermediateField.mem_fixingSubgroup_iff]
  let qI : Q.asIdeal.inertia Gal(Lm/Fk) →* Gal(E'/Fk) :=
    qHom.comp (Q.asIdeal.inertia Gal(Lm/Fk)).subtype
  have hinj_qI : Function.Injective qI := by
    rw [injective_iff_map_eq_one]
    intro x h
    have hmem : x.1 ∈ Q.asIdeal.inertia Gal(Lm/Fk) ⊓ E'.fixingSubgroup :=
      ⟨x.2, hker_q ▸ MonoidHom.mem_ker.mpr h⟩
    rw [hdisj_IE, Subgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  have : FiniteDimensional Fk Lm := Module.Finite.of_restrictScalars_finite ℚ Fk Lm
  let : Fintype (Q.asIdeal.inertia Gal(Lm/Fk)) := Fintype.ofFinite _
  let : Fintype Gal(E'/Fk) := Fintype.ofFinite _
  have hcard_GalE : Nat.card Gal(E'/Fk) = Module.finrank Fk Fm :=
    (IsGalois.card_aut_eq_finrank Fk E').trans eE'.symm.toLinearEquiv.finrank_eq
  have hbij_qI : Function.Bijective qI :=
    (Fintype.bijective_iff_injective_and_card qI).mpr
      ⟨hinj_qI, by simpa only [Nat.card_eq_fintype_card] using hcard_I.trans hcard_GalE.symm⟩
  have hfix_top : (K' ⊓ E').fixingSubgroup = ⊤ := by
    rw [IntermediateField.fixingSubgroup_inf, eq_top_iff]
    intro g _
    obtain ⟨i, hi⟩ := hbij_qI.2 (qHom g)
    have hrem : i.1⁻¹ * g ∈ E'.fixingSubgroup := hker_q ▸ MonoidHom.mem_ker.mpr (by
      rw [map_mul, map_inv]
      exact inv_mul_eq_one.mpr hi)
    have hmul : i.1 * (i.1⁻¹ * g) ∈ K'.fixingSubgroup ⊔ E'.fixingSubgroup :=
      mul_mem (Subgroup.mem_sup_left (hI_le_K' i.2)) (Subgroup.mem_sup_right hrem)
    rwa [mul_inv_cancel_left] at hmul
  have hbot_top : (⊥ : IntermediateField Fk Lm).fixingSubgroup = ⊤ :=
    eq_top_iff.mpr fun g _ ↦
      (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun _ ⟨x, hx⟩ ↦ hx ▸ g.commutes x
  rw [← InfiniteGalois.fixedField_fixingSubgroup (K' ⊓ E'), hfix_top, ← hbot_top,
    InfiniteGalois.fixedField_fixingSubgroup]

/-- **Surjectivity of relative norms in a totally ramified $\mathbb{Z}_p$-tower**
(Washington, §13.3, Lemma 13.14). -/
theorem surjective_zpLayerPClassNorm (p : ℕ) [hp : Fact p.Prime] (F L : Type*) [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : S.Nonempty) (hinf : ∀ n : ℕ, IsUnramifiedAtInfinitePlaces F (zpLayer p F L n))
    (htot : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L n))),
      w.under (𝓞 F) ∈ S → w.asIdeal.ramificationIdx (𝓞 F) = p ^ n) {k m : ℕ} (hkm : k ≤ m) :
    Function.Surjective (zpLayerPClassNorm p F L κ hkm) := by
  let Fk := zpLayer p F L k
  let Fm := zpLayer p F L m
  let : Algebra Fk Fm :=
    (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff p F L).mpr hkm)).toRingHom.toAlgebra
  have : IsScalarTower F Fk Fm := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsUnramifiedAtInfinitePlaces F Fk := hinf k
  have _ : IsUnramifiedAtInfinitePlaces F Fm := hinf m
  obtain ⟨Lk, _, _, _, _, _, artin_k, hLk⟩ := exists_isPHilbertField p Fk
  obtain ⟨Lm, _, _, _, _, _, artin_m, hLm⟩ := exists_isPHilbertField p Fm
  let : Algebra F Lm := ((algebraMap Fm Lm).comp (algebraMap F Fm)).toAlgebra
  have : IsScalarTower F Fm Lm := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨_, _⟩ := isGalois_and_unramifiedInf_of_isPHilbertField p (F := F) hLm
  obtain ⟨j, hj⟩ := exists_lift_of_isPHilbertField p hLk hLm
  let : Algebra Fk Lm := ((algebraMap Fm Lm).comp (algebraMap Fk Fm)).toAlgebra
  have : IsScalarTower Fk Fm Lm := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F Fk Lm := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsGalois Fk Lm := IsGalois.tower_top_of_isGalois F Fk Lm
  have : IsGalois Fk Fm := IsGalois.tower_top_of_isGalois F Fk Fm
  let jAlg : Lk →ₐ[Fk] Lm := { j with commutes' := hj }
  let K' : IntermediateField Fk Lm := jAlg.fieldRange
  let E' : IntermediateField Fk Lm := (IsScalarTower.toAlgHom Fk Fm Lm).fieldRange
  have : Normal Fk K' := jAlg.equivFieldRange.transfer_normal.mp inferInstance
  have : FiniteDimensional Fk Lk := Module.Finite.of_restrictScalars_finite ℚ Fk Lk
  let : FiniteDimensional Fk K' := Module.Finite.equiv jAlg.equivFieldRange.toLinearEquiv
  have : IsGalois E' Lm := IsGalois.tower_top_of_isGalois Fk E' Lm
  have hdisj : K' ⊓ E' = ⊥ := by
    obtain ⟨v1, hv1⟩ := hS
    obtain ⟨w0, hw0_p, hw0_o⟩ := (inferInstance : Nonempty (v1.asIdeal.primesOver (𝓞 Fm)))
    have : w0.IsPrime := hw0_p
    have : w0.LiesOver v1.asIdeal := hw0_o
    let wFm : HeightOneSpectrum (𝓞 Fm) :=
      ⟨w0, hw0_p, Ideal.ne_bot_of_liesOver_of_ne_bot v1.ne_bot w0⟩
    let wFk : HeightOneSpectrum (𝓞 Fk) := wFm.under (𝓞 Fk)
    have : wFm.asIdeal.LiesOver wFk.asIdeal := Ideal.LiesOver.mk rfl
    have : Module.Finite (𝓞 F) (𝓞 Fm) := Module.Finite.of_restrictScalars_finite ℤ _ _
    have : Module.Finite (𝓞 Fk) (𝓞 Fm) := Module.Finite.of_restrictScalars_finite ℤ _ _
    have hwFm_v1 : wFm.under (𝓞 F) = v1 := HeightOneSpectrum.ext (w0.over_def v1.asIdeal).symm
    have hwFk_v1 : wFk.under (𝓞 F) = v1 := HeightOneSpectrum.ext (w0.over_def v1.asIdeal).symm
    have ht := Ideal.ramificationIdx_tower (R := 𝓞 F) wFk.asIdeal wFm.asIdeal
    have hd := Module.finrank_mul_finrank F Fk Fm
    rw [htot m wFm (hwFm_v1 ▸ hv1), htot k wFk (hwFk_v1 ▸ hv1)] at ht
    rw [finrank_zpLayer, finrank_zpLayer] at hd
    exact inf_eq_bot_of_totallyRamified p hLk hLm jAlg wFm
      (Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos k) (ht.symm.trans hd.symm))
  have : FiniteDimensional Fk Lm := Module.Finite.of_restrictScalars_finite ℚ Fk Lm
  have : FiniteDimensional E' Lm := FiniteDimensional.right Fk E' Lm
  have hsurj_gal := IntermediateField.restrictRestrictAlgEquivMapHom_surjective K' E' hdisj
  intro ak
  let σk : Gal(Lk/Fk) := artin_k (Additive.toMul ak.toClass)
  obtain ⟨τE', hτE'⟩ := hsurj_gal (jAlg.equivFieldRange.symm.trans (σk.trans jAlg.equivFieldRange))
  obtain ⟨cm, hcm⟩ := artin_m.surjective
    { τE' with commutes' := fun x ↦ τE'.commutes ⟨algebraMap Fm Lm x, x, rfl⟩ }
  refine ⟨⟨Additive.ofMul cm⟩, zpLayerPClassGroup.ext (Additive.toMul.injective ?_)⟩
  have : Module.Finite (𝓞 Fk) (𝓞 Fm) := Module.Finite.of_restrictScalars_finite ℤ _ _
  rw [zpLayerPClassNorm_toClass, toMul_ofMul]
  refine artin_k.injective (AlgEquiv.ext fun y ↦ jAlg.injective ?_)
  have h1 := (artin_apply_lift_eq_relNorm p hLk hLm j hj cm y).symm
  rw [hcm] at h1
  have h2 := congrArg Subtype.val (AlgEquiv.ext_iff.mp hτE' (jAlg.equivFieldRange y))
  rw [IntermediateField.restrictRestrictAlgEquivMapHom_apply] at h2
  exact h1.trans (h2.trans (by
    change jAlg (σk (jAlg.equivFieldRange.symm (jAlg.equivFieldRange y))) = jAlg (σk y)
    rw [jAlg.equivFieldRange.symm_apply_apply]))

private lemma isAbelianGalois_of_decomp {Fk Fm Lm M : Type*} [Field Fk] [Field Fm] [Field Lm]
    [Field M] [Algebra Fk Fm] [Algebra Fm Lm] [Algebra Fk Lm] [IsScalarTower Fk Fm Lm]
    [Algebra Fk M] [Algebra M Lm] [IsScalarTower Fk M Lm] [IsGalois Fk M] [Normal Fk Lm]
    [IsMulCommutative Gal(Lm/Fm)] (u : Gal(Lm/Fk))
    (hu : AlgEquiv.restrictNormalHom M u = 1)
    (hdecomp : ∀ σ : Gal(Lm/Fk), ∃ b : Gal(Lm/Fm), ∃ r : ℕ, σ = b.restrictScalars Fk * u ^ r) :
    IsAbelianGalois Fk M where
  toIsGalois := inferInstance
  is_comm := ⟨fun g1 g2 ↦ by
    let rM : Gal(Lm/Fk) →* Gal(M/Fk) := AlgEquiv.restrictNormalHom M
    let emb : Gal(Lm/Fm) →* Gal(Lm/Fk) := AlgEquiv.restrictScalarsHom Fk
    obtain ⟨σ1, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Lm g1
    obtain ⟨σ2, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Lm g2
    obtain ⟨b1, r1, rfl⟩ := hdecomp σ1
    obtain ⟨b2, r2, rfl⟩ := hdecomp σ2
    change rM (emb b1 * u ^ r1) * rM (emb b2 * u ^ r2) =
      rM (emb b2 * u ^ r2) * rM (emb b1 * u ^ r1)
    rw [map_mul, map_pow, hu, one_pow, mul_one, map_mul, map_pow, hu, one_pow, mul_one,
      ← rM.map_mul, ← rM.map_mul, ← emb.map_mul, ← emb.map_mul,
      IsMulCommutative.is_comm.comm b1 b2]⟩

private lemma fixingSubgroup_le_of_normal_inertia_le {p : ℕ} [hp : Fact p.Prime]
    {Fk Fm Lm Lk : Type*} [Field Fk] [NumberField Fk] [Field Fm]
    [Field Lm] [NumberField Lm] [Field Lk] [NumberField Lk]
    [Algebra Fk Fm] [Algebra Fm Lm] [Algebra Fk Lm] [IsScalarTower Fk Fm Lm]
    [IsGalois Fk Lm] [IsAbelianGalois Fm Lm] [IsUnramifiedAtInfinitePlaces Fk Lm]
    [Algebra Fk Lk] [IsAbelianGalois Fk Lk] [IsUnramifiedAtInfinitePlaces Fk Lk]
    {artin_k : pPrimaryClassSubgroup p Fk ≃* Gal(Lk/Fk)} (hLk : IsPHilbertField p Fk Lk artin_k)
    (jAlg : Lk →ₐ[Fk] Lm) {N : ℕ} (hdeg : Module.finrank Fk Lm = p ^ N)
    (H' : Subgroup Gal(Lm/Fk)) [H'.Normal] (u : Gal(Lm/Fk)) (hu_mem : u ∈ H')
    (hdecomp : ∀ σ : Gal(Lm/Fk), ∃ b : Gal(Lm/Fm), ∃ r : ℕ, σ = b.restrictScalars Fk * u ^ r)
    (hI_le : ∀ Q : HeightOneSpectrum (𝓞 Lm), Q.asIdeal.inertia Gal(Lm/Fk) ≤ H') :
    jAlg.fieldRange.fixingSubgroup ≤ H' := by
  let Mk : IntermediateField Fk Lm := IntermediateField.fixedField H'
  have : FiniteDimensional Fk Lm := Module.Finite.of_restrictScalars_finite ℚ Fk Lm
  have : NumberField Mk := NumberField.of_module_finite Fk Mk
  have hu1 : AlgEquiv.restrictNormalHom Mk u = 1 :=
    AlgEquiv.ext fun z ↦ Mk.val.injective
      ((AlgEquiv.restrictNormal_commutes u Mk z).trans (z.2 ⟨u, hu_mem⟩))
  have : IsAbelianGalois Fk Mk := isAbelianGalois_of_decomp u hu1 hdecomp
  have hdvd : Module.finrank Fk Mk ∣ p ^ N :=
    ⟨Module.finrank Mk Lm, by rw [← hdeg, ← Module.finrank_mul_finrank Fk Mk Lm]⟩
  rcases (Nat.dvd_prime_pow hp.out).mp hdvd with ⟨t, _, ht⟩
  have hinfMk : IsUnramifiedAtInfinitePlaces Fk Mk := IsUnramifiedAtInfinitePlaces.bot Fk Mk Lm
  have hurMk : ∀ w : HeightOneSpectrum (𝓞 Mk), Algebra.IsUnramifiedAt (𝓞 Fk) w.asIdeal := by
    intro w
    obtain ⟨Q0, hQ0_p, hQ0_o⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 Lm)))
    have : Q0.IsPrime := hQ0_p
    have : Q0.LiesOver w.asIdeal := hQ0_o
    let Q : HeightOneSpectrum (𝓞 Lm) :=
      ⟨Q0, hQ0_p, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q0⟩
    have hw_eq : w = Q.under (𝓞 Mk) := HeightOneSpectrum.ext (Q0.over_def w.asIdeal)
    rw [hw_eq, isUnramifiedAt_under_iff_inertia_le_fixingSubgroup Mk Q,
      IntermediateField.fixingSubgroup_fixedField]
    exact hI_le Q
  obtain ⟨jM⟩ := nonempty_algHom_of_isPHilbertField p hLk ⟨t, ht⟩ hurMk hinfMk
  let fMk : Mk →ₐ[Fk] Lm := jAlg.comp jM
  have hf_le : fMk.fieldRange ≤ Mk := fun _ ⟨z, hz⟩ ↦
    hz ▸ AlgHom.restrictNormal_commutes fMk Mk z ▸ (fMk.restrictNormal Mk z).2
  have : FiniteDimensional Fk Mk := Module.Finite.of_restrictScalars_finite ℚ Fk Mk
  have : FiniteDimensional Fk fMk.fieldRange :=
    Module.Finite.equiv fMk.equivFieldRange.toLinearEquiv
  have hf_eq : fMk.fieldRange = Mk := IntermediateField.toSubalgebra_injective
    (Subalgebra.toSubmodule_injective
      (Submodule.eq_of_le_of_finrank_eq hf_le fMk.equivFieldRange.toLinearEquiv.finrank_eq.symm))
  have hMk_le : Mk ≤ jAlg.fieldRange := hf_eq ▸ fun _ ⟨z, hz⟩ ↦ hz ▸ ⟨jM z, rfl⟩
  exact IntermediateField.fixingSubgroup_fixedField H' ▸
    IntermediateField.fixingSubgroup_antitone hMk_le

private lemma exists_normal_subgroup_hk {p k m : ℕ} [hp : Fact p.Prime] {G Am : Type*}
    [Group G] [AddCommGroup Am] [Module ℤ_[p]⟦X⟧ Am] {ψ : Am → G}
    (hψ_zero : ψ 0 = 1) (hψ_add : ∀ a b : Am, ψ (a + b) = ψ a * ψ b)
    (hψ_inj : Function.Injective ψ) {τ1 : G}
    (hτ1_pm : τ1 ^ (p ^ m) = 1) (hkm : k ≤ m)
    (hconj : ∀ (j : ℕ) (a : Am),
      τ1 ^ j * ψ a * (τ1 ^ j)⁻¹ = ψ (((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ j) • a))
    (hdecomp : ∀ g : G, ∃ (b : Am) (j : ℕ), g = ψ b * τ1 ^ j)
    (hpow_ne : ∀ r : ℕ, (τ1 ^ (p ^ k)) ^ r ∈ Set.range ψ → (τ1 ^ (p ^ k)) ^ r = 1)
    (Yk : Submodule ℤ_[p]⟦X⟧ Am) (homega : ∀ b : Am, omegaSeries p ℤ_[p] k • b ∈ Yk) :
    ∃ Hk : Subgroup G, Hk.Normal ∧ (∀ a : Am, ψ a ∈ Hk ↔ a ∈ Yk) ∧
      ∀ y ∈ Yk, ∀ r : ℕ, ψ y * (τ1 ^ (p ^ k)) ^ r ∈ Hk := by
  have hψ_neg (a : Am) : ψ (-a) = (ψ a)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hψ_add, neg_add_cancel, hψ_zero])
  have hψ_comm (a b : Am) : ψ a * ψ b = ψ b * ψ a := by rw [← hψ_add, add_comm, hψ_add]
  let uk : G := τ1 ^ (p ^ k)
  have huk_pow_one : uk ^ (p ^ (m - k)) = 1 := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hkm, hτ1_pm]
  have huk_conj (r : ℕ) (b : Am) :
      uk ^ r * ψ b * (uk ^ r)⁻¹ = ψ (((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ k * r)) • b) := by
    simpa only [uk, ← pow_mul] using hconj (p ^ k * r) b
  have huk_comm_mem (r : ℕ) : ∀ b : Am, ∃ y ∈ Yk, uk ^ r * ψ b * (uk ^ r)⁻¹ = ψ y * ψ b := by
    induction r with
    | zero => exact fun _ ↦ ⟨0, Yk.zero_mem, by simp [hψ_zero]⟩
    | succ r ih =>
      intro b
      obtain ⟨y, hy, hy_eq⟩ := ih (((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ k)) • b)
      refine ⟨y + omegaSeries p ℤ_[p] k • b, add_mem hy (homega b), ?_⟩
      have h1 : uk * ψ b * uk⁻¹ = ψ (((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ k)) • b) := by
        simpa using huk_conj 1 b
      have h2 : ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ k)) • b = omegaSeries p ℤ_[p] k • b + b := by
        rw [omegaSeries_eq_one_add_X_pow_sub_one, sub_smul, one_smul, sub_add_cancel]
      calc uk ^ (r + 1) * ψ b * (uk ^ (r + 1))⁻¹
          = uk ^ r * (uk * ψ b * uk⁻¹) * (uk ^ r)⁻¹ := by
              rw [pow_succ]
              group
        _ = ψ (y + omegaSeries p ℤ_[p] k • b) * ψ b := by
              rw [h1, hy_eq, h2, hψ_add, hψ_add, mul_assoc]
  let Hk : Subgroup G :=
    { carrier := {g | ∃ y ∈ Yk, ∃ r : ℕ, g = ψ y * uk ^ r}
      one_mem' := ⟨0, Yk.zero_mem, 0, by simp [hψ_zero]⟩
      mul_mem' := by
        rintro _ _ ⟨y1, hy1, r1, rfl⟩ ⟨y2, hy2, r2, rfl⟩
        refine ⟨y1 + ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ k * r1)) • y2,
          add_mem hy1 (Yk.smul_mem _ hy2), r1 + r2, ?_⟩
        calc (ψ y1 * uk ^ r1) * (ψ y2 * uk ^ r2)
            = ψ y1 * (uk ^ r1 * ψ y2 * (uk ^ r1)⁻¹) * uk ^ (r1 + r2) := by
                rw [pow_add]
                group
          _ = ψ (y1 + ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ k * r1)) • y2) * uk ^ (r1 + r2) := by
                rw [huk_conj r1 y2, ← hψ_add]
      inv_mem' := by
        rintro _ ⟨y, hy, r, rfl⟩
        let M0 := p ^ (m - k)
        let t := M0 - r % M0
        have hlt : r % M0 < M0 := Nat.mod_lt r (pow_pos hp.out.pos _)
        have hdiv := Nat.div_add_mod r M0
        have hadd : r + t = M0 * (r / M0 + 1) := by
          dsimp only [t]
          rw [mul_add, mul_one]
          omega
        have hrt : uk ^ r * uk ^ t = 1 := by rw [← pow_add, hadd, pow_mul, huk_pow_one, one_pow]
        refine ⟨((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ k * t)) • (-y),
          Yk.smul_mem _ (neg_mem hy), t, ?_⟩
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hrt, ← hψ_neg]
        calc uk ^ t * ψ (-y) = (uk ^ t * ψ (-y) * (uk ^ t)⁻¹) * uk ^ t := by group
          _ = ψ (((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ k * t)) • (-y)) * uk ^ t := by
                rw [huk_conj] }
  refine ⟨Hk, ⟨fun h hh g ↦ ?_⟩, fun a ↦ ⟨fun ⟨y, hy, r, heq⟩ ↦ ?_, fun ha ↦ ⟨a, ha, 0, by simp⟩⟩,
    fun y hy r ↦ ⟨y, hy, r, rfl⟩⟩
  · rcases hh with ⟨y, hy, r, rfl⟩
    obtain ⟨b, j, rfl⟩ := hdecomp g
    have hstep1 : τ1 ^ j * (ψ y * uk ^ r) * (τ1 ^ j)⁻¹ =
        ψ (((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ j) • y) * uk ^ r := by
      have hcomm_u : τ1 ^ j * uk ^ r * (τ1 ^ j)⁻¹ = uk ^ r := by
        dsimp only [uk]
        rw [← pow_mul, ← pow_add, add_comm, pow_add, mul_inv_cancel_right]
      calc τ1 ^ j * (ψ y * uk ^ r) * (τ1 ^ j)⁻¹
          = (τ1 ^ j * ψ y * (τ1 ^ j)⁻¹) * (τ1 ^ j * uk ^ r * (τ1 ^ j)⁻¹) := by group
        _ = ψ (((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ j) • y) * uk ^ r := by rw [hconj, hcomm_u]
    obtain ⟨z, hz, hz_eq⟩ := huk_comm_mem r b
    have hstep2 : ψ b * uk ^ r * (ψ b)⁻¹ = ψ (-z) * uk ^ r := by
      have h1 : uk ^ r * ψ b = ψ z * ψ b * uk ^ r := eq_mul_of_mul_inv_eq hz_eq
      calc ψ b * uk ^ r * (ψ b)⁻¹ = (ψ z)⁻¹ * (ψ z * ψ b * uk ^ r) * (ψ b)⁻¹ := by group
        _ = (ψ z)⁻¹ * (uk ^ r * ψ b) * (ψ b)⁻¹ := by rw [← h1]
        _ = ψ (-z) * uk ^ r := by rw [hψ_neg, mul_assoc, mul_inv_cancel_right]
    let y' := ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ j) • y
    refine ⟨y' + (-z), add_mem (Yk.smul_mem _ hy) (neg_mem hz), r, ?_⟩
    calc (ψ b * τ1 ^ j) * (ψ y * uk ^ r) * (ψ b * τ1 ^ j)⁻¹
        = ψ b * (τ1 ^ j * (ψ y * uk ^ r) * (τ1 ^ j)⁻¹) * (ψ b)⁻¹ := by group
      _ = (ψ b * ψ y' * (ψ b)⁻¹) * (ψ b * uk ^ r * (ψ b)⁻¹) := by
            rw [hstep1]
            dsimp only [y']
            group
      _ = ψ (y' + (-z)) * uk ^ r := by
            rw [hψ_comm b y', mul_inv_cancel_right, hstep2, ← mul_assoc, ← hψ_add]
  · have huk_one : uk ^ r = 1 :=
      hpow_ne r ⟨-y + a, by rw [hψ_add, hψ_neg, heq, inv_mul_cancel_left]⟩
    rw [huk_one, mul_one] at heq
    exact hψ_inj heq ▸ hy

private lemma inertia_eq_bot_of_unramified_tower {F Fm Lm : Type*} [Field F] [NumberField F]
    [Field Fm] [NumberField Fm] [Field Lm] [NumberField Lm] [Algebra F Fm] [Algebra Fm Lm]
    [Algebra F Lm] [IsScalarTower F Fm Lm] [IsGalois F Lm] (Q : HeightOneSpectrum (𝓞 Lm))
    (hurF : Algebra.IsUnramifiedAt (𝓞 F) (Q.under (𝓞 Fm)).asIdeal)
    (hurFm : Algebra.IsUnramifiedAt (𝓞 Fm) Q.asIdeal) :
    Q.asIdeal.inertia Gal(Lm/F) = ⊥ := by
  have : Q.asIdeal.IsMaximal := Q.isMaximal
  have : Q.asIdeal.LiesOver (Q.under (𝓞 Fm)).asIdeal := Ideal.LiesOver.mk rfl
  have : Module.Finite (𝓞 F) (𝓞 Lm) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : IsGaloisGroup Gal(Lm/F) (𝓞 F) (𝓞 Lm) :=
    IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ F Lm _ _
  have : Module.Finite (𝓞 F) (𝓞 Fm) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Module.Finite (𝓞 Fm) (𝓞 Lm) := Module.Finite.of_restrictScalars_finite ℤ _ _
  let : Field (𝓞 F ⧸ Q.asIdeal.under (𝓞 F)) := Ideal.Quotient.field _
  have : Finite (𝓞 F ⧸ Q.asIdeal.under (𝓞 F)) :=
    Ring.HasFiniteQuotients.finiteQuotient (Q.under (𝓞 F)).ne_bot
  let : Field (𝓞 Lm ⧸ Q.asIdeal) := Ideal.Quotient.field _
  rw [Subgroup.eq_bot_iff_card,
    Ideal.card_inertia_eq_ramificationIdx_of_isSeparable (R := 𝓞 F) (G := Gal(Lm/F)),
    Ideal.ramificationIdx_tower (R := 𝓞 F) (Q.under (𝓞 Fm)).asIdeal Q.asIdeal,
    Ideal.ramificationIdx_eq_one (Q.under (𝓞 Fm)).asIdeal (𝓞 F),
    Ideal.ramificationIdx_eq_one Q.asIdeal (𝓞 Fm), one_mul]

private lemma exists_inertia_generators (p : ℕ) [hp : Fact p.Prime] (F L : Type*) [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : S.Nonempty) (m : ℕ)
    (htot : ∀ w : HeightOneSpectrum (𝓞 (zpLayer p F L m)),
      w.under (𝓞 F) ∈ S → w.asIdeal.ramificationIdx (𝓞 F) = p ^ m)
    {Lm : Type*} [Field Lm] [NumberField Lm] [Algebra (zpLayer p F L m) Lm]
    [IsAbelianGalois (zpLayer p F L m) Lm] [IsUnramifiedAtInfinitePlaces (zpLayer p F L m) Lm]
    [Algebra F Lm] [IsScalarTower F (zpLayer p F L m) Lm] [IsGalois F Lm]
    {artin_m : pPrimaryClassSubgroup p (zpLayer p F L m) ≃* Gal(Lm/zpLayer p F L m)}
    (hLm : IsPHilbertField p (zpLayer p F L m) Lm artin_m) :
    let Fm := zpLayer p F L m
    let ψ : zpLayerPClassGroup p F L κ m → Gal(Lm/F) :=
      fun a ↦ (artin_m (Additive.toMul a.toClass)).restrictScalars F
    (ψ 0 = 1 ∧ (∀ a b, ψ (a + b) = ψ a * ψ b) ∧ (∀ a, ψ (-a) = (ψ a)⁻¹) ∧
      Function.Injective ψ ∧
      (∀ g, g ∈ (AlgEquiv.restrictNormalHom Fm).ker ↔ ∃ a, ψ a = g) ∧
      ∀ (g : Gal(Lm/F)) (r : ℕ) (a : zpLayerPClassGroup p F L κ m),
        AlgEquiv.restrictNormalHom Fm g = zpLayerCanonicalGen p F L κ m ^ r →
        g * ψ a * g⁻¹ = ψ (((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ r) • a)) ∧
    ∃ (Qv : S → HeightOneSpectrum (𝓞 Lm)) (τ : S → Gal(Lm/F)) (v1 : S)
      (a_S : S → zpLayerPClassGroup p F L κ m),
      (∀ v : S, (Qv v).asIdeal.LiesOver v.1.asIdeal) ∧
      (∀ v : S, ((Qv v).asIdeal.inertia Gal(Lm/F)) ⊓ (AlgEquiv.restrictNormalHom Fm).ker = ⊥) ∧
      (∀ v : S, τ v ∈ (Qv v).asIdeal.inertia Gal(Lm/F)) ∧
      (∀ v : S, AlgEquiv.restrictNormalHom Fm (τ v) = zpLayerCanonicalGen p F L κ m) ∧
      (∀ v : S, (Qv v).asIdeal.inertia Gal(Lm/F) = Subgroup.zpowers (τ v)) ∧
      (∀ (v : S) (n : ℕ), (τ v) ^ n =
        ψ ((∑ i ∈ Finset.range n, (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ i) • a_S v) * (τ v1) ^ n) ∧
      (∀ v : S, (τ v) ^ (p ^ m) = 1) ∧
      ∀ g : Gal(Lm/F), ∃ (b : zpLayerPClassGroup p F L κ m) (j : ℕ), g = ψ b * (τ v1) ^ j := by
  intro Fm ψ
  let G := Gal(Lm/F)
  let resFm : G →* Gal(Fm/F) := AlgEquiv.restrictNormalHom Fm
  let γm : Gal(Fm/F) := zpLayerCanonicalGen p F L κ m
  have hord_γm : orderOf γm = p ^ m := orderOf_zpLayerCanonicalGen p F L κ m
  let Am := zpLayerPClassGroup p F L κ m
  have hψ_zero : ψ 0 = 1 := by
    dsimp only [ψ]
    rw [zpLayerPClassGroup.toClass_zero, toMul_zero, map_one]
    rfl
  have hψ_add (a b : Am) : ψ (a + b) = ψ a * ψ b := by
    dsimp only [ψ]
    rw [zpLayerPClassGroup.toClass_add, toMul_add, map_mul]
    rfl
  have hψ_neg (a : Am) : ψ (-a) = (ψ a)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hψ_add, neg_add_cancel, hψ_zero])
  have hψ_inj : Function.Injective ψ := fun a b hab ↦
    zpLayerPClassGroup.ext (Additive.toMul.injective
      (artin_m.injective (AlgEquiv.restrictScalars_injective F hab)))
  have hψ_comm (a b : Am) : ψ a * ψ b = ψ b * ψ a := by rw [← hψ_add, add_comm, hψ_add]
  have hψ_ker : ∀ g : G, g ∈ resFm.ker ↔ ∃ a : Am, ψ a = g := fun g ↦
    ⟨fun hg ↦ by
      let σ : Gal(Lm/Fm) :=
        { g with
          commutes' := fun x ↦
            (AlgEquiv.restrictNormal_commutes g Fm x).symm.trans
              (congrArg (algebraMap Fm Lm) (AlgEquiv.ext_iff.mp hg x)) }
      obtain ⟨c, hc⟩ := artin_m.surjective σ
      exact ⟨⟨Additive.ofMul c⟩, AlgEquiv.ext fun z ↦ congrArg (fun f : Gal(Lm/Fm) ↦ f z) hc⟩,
     fun ⟨a, ha⟩ ↦ ha ▸ MonoidHom.mem_ker.mpr (AlgEquiv.ext fun x ↦ (algebraMap Fm Lm).injective
      ((AlgEquiv.restrictNormal_commutes (ψ a) Fm x).trans
        ((artin_m (Additive.toMul a.toClass)).commutes x)))⟩
  have hψ_conj : ∀ (g : G) (r : ℕ) (a : Am), resFm g = γm ^ r →
      g * ψ a * g⁻¹ = ψ (((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ r) • a) := fun g r a hres ↦ by
    rw [one_add_X_pow_smul_zpLayerPClassGroup, conj_artin_eq_galAct p hLm, hres]
    rfl
  have hex_Q : ∀ v : S, ∃ Q : HeightOneSpectrum (𝓞 Lm),
      Q.asIdeal.LiesOver v.1.asIdeal ∧ (Q.asIdeal.inertia G) ⊓ resFm.ker = ⊥ ∧
      ∃ τ : G, τ ∈ Q.asIdeal.inertia G ∧ resFm τ = γm ∧
        Q.asIdeal.inertia G = Subgroup.zpowers τ := fun v ↦ by
    obtain ⟨w0, hw0_p, hw0_o⟩ := (inferInstance : Nonempty (v.1.asIdeal.primesOver (𝓞 Fm)))
    have : w0.IsPrime := hw0_p
    have : w0.LiesOver v.1.asIdeal := hw0_o
    obtain ⟨Q0, hQ0_p, hQ0_o⟩ := (inferInstance : Nonempty (w0.primesOver (𝓞 Lm)))
    have : Q0.IsPrime := hQ0_p
    have : Q0.LiesOver w0 := hQ0_o
    have hQ0_v : Q0.LiesOver v.1.asIdeal := Ideal.LiesOver.trans Q0 w0 v.1.asIdeal
    let Q : HeightOneSpectrum (𝓞 Lm) :=
      ⟨Q0, hQ0_p, Ideal.ne_bot_of_liesOver_of_ne_bot v.1.ne_bot Q0⟩
    have : Q.asIdeal.IsMaximal := Q.isMaximal
    have : Module.Finite (𝓞 Fm) (𝓞 Lm) := Module.Finite.of_restrictScalars_finite ℤ _ _
    have : IsGaloisGroup Gal(Lm/Fm) (𝓞 Fm) (𝓞 Lm) :=
      IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ Fm Lm _ _
    have : Module.Finite (𝓞 F) (𝓞 Lm) := Module.Finite.of_restrictScalars_finite ℤ _ _
    have : IsGaloisGroup G (𝓞 F) (𝓞 Lm) := IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ F Lm _ _
    have hdisj_I : (Q.asIdeal.inertia G) ⊓ resFm.ker = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      rintro g ⟨hgI, hgK⟩
      obtain ⟨a, rfl⟩ := (hψ_ker g).mp hgK
      have hσI : artin_m (Additive.toMul a.toClass) ∈ Q.asIdeal.inertia Gal(Lm/Fm) :=
        Ideal.mem_inertia.mpr fun x ↦ Ideal.mem_inertia.mp hgI x
      rw [(Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal Q.asIdeal).mp
        (hLm.isUnramifiedAt Q), Subgroup.mem_bot] at hσI
      exact congrArg (AlgEquiv.restrictScalars F) hσI
    let wFm : HeightOneSpectrum (𝓞 Fm) :=
      ⟨w0, hw0_p, Ideal.ne_bot_of_liesOver_of_ne_bot v.1.ne_bot w0⟩
    have hwFm_v : wFm.under (𝓞 F) = v.1 := HeightOneSpectrum.ext (w0.over_def v.1.asIdeal).symm
    have hQ_ram_Fm : Q.asIdeal.ramificationIdx (𝓞 Fm) = 1 := by
      have : Algebra.IsUnramifiedAt (𝓞 Fm) Q.asIdeal := hLm.isUnramifiedAt Q
      exact Ideal.ramificationIdx_eq_one Q.asIdeal (𝓞 Fm)
    let : Field (𝓞 F ⧸ Q.asIdeal.under (𝓞 F)) := Ideal.Quotient.field _
    have : Finite (𝓞 F ⧸ Q.asIdeal.under (𝓞 F)) :=
      Ring.HasFiniteQuotients.finiteQuotient (Q.under (𝓞 F)).ne_bot
    let : Field (𝓞 Lm ⧸ Q.asIdeal) := Ideal.Quotient.field _
    have hcard_I : Nat.card (Q.asIdeal.inertia G) = p ^ m := by
      rw [Ideal.card_inertia_eq_ramificationIdx_of_isSeparable (R := 𝓞 F) (G := G),
        Ideal.ramificationIdx_tower (R := 𝓞 F) w0 Q.asIdeal, htot wFm (hwFm_v ▸ v.2),
        hQ_ram_Fm, mul_one]
    have hcard_Gal : Nat.card Gal(Fm/F) = p ^ m :=
      (IsGalois.card_aut_eq_finrank F Fm).trans (finrank_zpLayer p F L m)
    let resI : Q.asIdeal.inertia G →* Gal(Fm/F) := resFm.comp (Q.asIdeal.inertia G).subtype
    have hinj_I : Function.Injective resI := (injective_iff_map_eq_one resI).mpr fun ⟨g, hg⟩ h ↦
      Subtype.ext (Subgroup.mem_bot.mp (hdisj_I ▸ ⟨hg, h⟩))
    have : Finite (Q.asIdeal.inertia G) := inferInstance
    let : Fintype (Q.asIdeal.inertia G) := Fintype.ofFinite _
    let : Fintype Gal(Fm/F) := Fintype.ofFinite _
    have hbij_I : Function.Bijective resI :=
      (Fintype.bijective_iff_injective_and_card resI).mpr
        ⟨hinj_I, by simpa only [Nat.card_eq_fintype_card] using hcard_I.trans hcard_Gal.symm⟩
    let eqvI : Q.asIdeal.inertia G ≃* Gal(Fm/F) := MulEquiv.ofBijective resI hbij_I
    let τI := eqvI.symm γm
    have hord_τ : orderOf τI.1 = p ^ m :=
      (Subgroup.orderOf_mk τI.1 τI.2).symm.trans ((MulEquiv.orderOf_eq eqvI.symm γm).trans hord_γm)
    have hzp : Subgroup.zpowers τI.1 = Q.asIdeal.inertia G :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr τI.2)
        (hcard_I.trans ((Nat.card_zpowers τI.1).trans hord_τ).symm).le
    exact ⟨Q, hQ0_v, hdisj_I, τI.1, τI.2, eqvI.apply_symm_apply γm, hzp.symm⟩
  obtain ⟨Qv, τ, hQv_over, hQv_disj, hτ_mem, hτ_res, hQv_zp⟩ :
      ∃ (Qv : S → HeightOneSpectrum (𝓞 Lm)) (τ : S → G),
        (∀ v : S, (Qv v).asIdeal.LiesOver v.1.asIdeal) ∧
        (∀ v : S, ((Qv v).asIdeal.inertia G) ⊓ resFm.ker = ⊥) ∧
        (∀ v : S, τ v ∈ (Qv v).asIdeal.inertia G) ∧
        (∀ v : S, resFm (τ v) = γm) ∧
        ∀ v : S, (Qv v).asIdeal.inertia G = Subgroup.zpowers (τ v) :=
    ⟨fun v ↦ (hex_Q v).choose, fun v ↦ (hex_Q v).choose_spec.2.2.choose,
      fun v ↦ (hex_Q v).choose_spec.1, fun v ↦ (hex_Q v).choose_spec.2.1,
      fun v ↦ (hex_Q v).choose_spec.2.2.choose_spec.1,
      fun v ↦ (hex_Q v).choose_spec.2.2.choose_spec.2.1,
      fun v ↦ (hex_Q v).choose_spec.2.2.choose_spec.2.2⟩
  obtain ⟨v1⟩ : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have ha_ex (v : S) : ∃ a : Am, ψ a = τ v * (τ v1)⁻¹ :=
    (hψ_ker _).mp (by rw [MonoidHom.mem_ker, map_mul, map_inv, hτ_res, hτ_res, mul_inv_cancel])
  obtain ⟨a_S, ha_spec⟩ : ∃ a_S : S → Am, ∀ v : S, τ v = ψ (a_S v) * τ v1 :=
    ⟨fun v ↦ (ha_ex v).choose, fun v ↦ by rw [(ha_ex v).choose_spec, inv_mul_cancel_right]⟩
  let uX : ℤ_[p]⟦X⟧ := 1 + PowerSeries.X
  have hτ_pow (v : S) (n : ℕ) :
      (τ v) ^ n = ψ ((∑ i ∈ Finset.range n, uX ^ i) • a_S v) * (τ v1) ^ n := by
    induction n with
    | zero => simp [hψ_zero]
    | succ n ih =>
      have hconj := hψ_conj ((τ v1) ^ n) n (a_S v) (by rw [map_pow, hτ_res])
      calc (τ v) ^ (n + 1)
          = (ψ ((∑ i ∈ Finset.range n, uX ^ i) • a_S v) * (τ v1) ^ n) *
              (ψ (a_S v) * τ v1) := by rw [pow_succ, ih, ← ha_spec v]
        _ = ψ ((∑ i ∈ Finset.range n, uX ^ i) • a_S v) *
              ((τ v1) ^ n * ψ (a_S v) * ((τ v1) ^ n)⁻¹) * (τ v1) ^ (n + 1) := by
              rw [pow_succ]
              group
        _ = ψ ((∑ i ∈ Finset.range (n + 1), uX ^ i) • a_S v) *
              (τ v1) ^ (n + 1) := by
              rw [hconj, ← hψ_add, Finset.sum_range_succ, add_smul]
  have hτ_pm_one : ∀ v : S, (τ v) ^ (p ^ m) = 1 := fun v ↦ by
    have hker : (τ v) ^ (p ^ m) ∈ resFm.ker :=
      MonoidHom.mem_ker.mpr (by rw [map_pow, hτ_res, ← hord_γm, pow_orderOf_eq_one])
    have h1 : (τ v) ^ (p ^ m) ∈ (Qv v).asIdeal.inertia G ⊓ resFm.ker :=
      ⟨pow_mem (hτ_mem v) _, hker⟩
    rwa [hQv_disj v, Subgroup.mem_bot] at h1
  have hG_decomp : ∀ g : G, ∃ (b : Am) (j : ℕ), g = ψ b * (τ v1) ^ j := fun g ↦ by
    have hsurj_z : Subgroup.zpowers γm = ⊤ :=
      Subgroup.eq_top_of_card_eq _
        (((Nat.card_zpowers γm).trans hord_γm).trans
          ((IsGalois.card_aut_eq_finrank F Fm).trans (finrank_zpLayer p F L m)).symm)
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp (hsurj_z ▸ Subgroup.mem_top (resFm g))
    let j : ℕ := (s % (p ^ m : ℕ)).toNat
    have hj_mod : (j : ℤ) = s % (p ^ m : ℕ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg s (Nat.cast_ne_zero.mpr (pow_ne_zero m hp.out.ne_zero)))
    have hγ_j : γm ^ j = resFm g := by
      rw [← zpow_natCast, hj_mod, ← hord_γm, zpow_mod_orderOf, hs]
    obtain ⟨b, hb⟩ := (hψ_ker (g * ((τ v1) ^ j)⁻¹)).mp
      (by rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hτ_res, hγ_j, mul_inv_cancel])
    exact ⟨b, j, by rw [hb, inv_mul_cancel_right]⟩
  exact ⟨⟨hψ_zero, hψ_add, hψ_neg, hψ_inj, hψ_ker, hψ_conj⟩,
    Qv, τ, v1, a_S, hQv_over, hQv_disj, hτ_mem, hτ_res, hQv_zp, hτ_pow, hτ_pm_one, hG_decomp⟩

private lemma ker_zpLayerPClassNorm_aux (p : ℕ) [hp : Fact p.Prime] (F L : Type*) [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : S.Nonempty) (hinf : ∀ n : ℕ, IsUnramifiedAtInfinitePlaces F (zpLayer p F L n))
    (hur : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L n))),
      w.under (𝓞 F) ∉ S → Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal)
    (htot : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L n))),
      w.under (𝓞 F) ∈ S → w.asIdeal.ramificationIdx (𝓞 F) = p ^ n) (m : ℕ) :
    ∃ a_S : S → zpLayerPClassGroup p F L κ m,
      ∀ {k : ℕ} (hkm : k ≤ m), LinearMap.ker (zpLayerPClassNorm p F L κ hkm) =
        nuSeries p ℤ_[p] 0 k •
          ((PowerSeries.X : ℤ_[p]⟦X⟧) • ⊤ ⊔ Submodule.span ℤ_[p]⟦X⟧ (Set.range a_S)) := by
  let Fm := zpLayer p F L m
  have _ : IsUnramifiedAtInfinitePlaces F Fm := hinf m
  obtain ⟨Lm, _, _, _, _, _, artin_m, hLm⟩ := exists_isPHilbertField p Fm
  let : Algebra F Lm := ((algebraMap Fm Lm).comp (algebraMap F Fm)).toAlgebra
  have : IsScalarTower F Fm Lm := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨_, _⟩ := isGalois_and_unramifiedInf_of_isPHilbertField p (F := F) hLm
  let G := Gal(Lm/F)
  let γm : Gal(Fm/F) := zpLayerCanonicalGen p F L κ m
  have hord_γm : orderOf γm = p ^ m := orderOf_zpLayerCanonicalGen p F L κ m
  let Am := zpLayerPClassGroup p F L κ m
  let ψ : Am → G := fun a ↦ (artin_m (Additive.toMul a.toClass)).restrictScalars F
  obtain ⟨⟨hψ_zero, hψ_add, hψ_neg, hψ_inj, hψ_ker, hψ_conj⟩, Qv, τ, v1, a_S, hQv_over, hQv_disj,
    hτ_mem, hτ_res, hQv_zp, hτ_pow, hτ_pm_one, hG_decomp⟩ :=
    exists_inertia_generators p F L κ hS m (htot m) hLm
  let Wm : Submodule ℤ_[p]⟦X⟧ Am :=
    (PowerSeries.X : ℤ_[p]⟦X⟧) • ⊤ ⊔ Submodule.span ℤ_[p]⟦X⟧ (Set.range a_S)
  refine ⟨a_S, fun {k} hkm ↦ ?_⟩
  let Yk : Submodule ℤ_[p]⟦X⟧ Am := nuSeries p ℤ_[p] 0 k • Wm
  have homega_mem : ∀ b : Am, omegaSeries p ℤ_[p] k • b ∈ Yk := fun b ↦ by
    have heq : omegaSeries p ℤ_[p] k = nuSeries p ℤ_[p] 0 k * PowerSeries.X := by
      rw [← omegaSeries_zero p ℤ_[p], nuSeries_mul_omegaSeries p ℤ_[p] (Nat.zero_le k)]
    rw [heq, mul_smul]
    exact Submodule.smul_mem_pointwise_smul (PowerSeries.X • b) _ Wm
      (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul b _ ⊤ trivial))
  have hnu_a_mem : ∀ v : S, nuSeries p ℤ_[p] 0 k • a_S v ∈ Yk := fun v ↦
    Submodule.smul_mem_pointwise_smul (a_S v) _ Wm
      (Submodule.mem_sup_right (Submodule.subset_span ⟨v, rfl⟩))
  let uk : G := (τ v1) ^ (p ^ k)
  have huk_conj (r : ℕ) (b : Am) :
      uk ^ r * ψ b * (uk ^ r)⁻¹ = ψ (((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ k * r)) • b) :=
    hψ_conj (uk ^ r) (p ^ k * r) b (by rw [map_pow, map_pow, hτ_res, ← pow_mul])
  obtain ⟨Hk, hHk_norm, hψ_mem_Hk_iff, hmem_Hk_mk⟩ :=
    exists_normal_subgroup_hk (ψ := ψ) hψ_zero hψ_add hψ_inj (hτ_pm_one v1) hkm
      (fun j a ↦ hψ_conj ((τ v1) ^ j) j a (by rw [map_pow, hτ_res])) hG_decomp
      (fun r ⟨c, hc⟩ ↦ Subgroup.mem_bot.mp (hQv_disj v1 ▸
        ⟨pow_mem (pow_mem (hτ_mem v1) _) r, (hψ_ker _).mpr ⟨c, hc⟩⟩)) Yk homega_mem
  let Fk := zpLayer p F L k
  let : Algebra Fk Fm :=
    (IntermediateField.inclusion ((zpLayer_le_zpLayer_iff p F L).mpr hkm)).toRingHom.toAlgebra
  have : IsScalarTower F Fk Fm := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨Lk, _, _, _, _, _, artin_k, hLk⟩ := exists_isPHilbertField p Fk
  obtain ⟨j, hj⟩ := exists_lift_of_isPHilbertField p hLk hLm
  let : Algebra Fk Lm := ((algebraMap Fm Lm).comp (algebraMap Fk Fm)).toAlgebra
  have : IsScalarTower Fk Fm Lm := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F Fk Lm := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsGalois Fk Lm := IsGalois.tower_top_of_isGalois F Fk Lm
  let jAlg : Lk →ₐ[Fk] Lm := { j with commutes' := hj }
  let embk : Gal(Lm/Fk) →* G := AlgEquiv.restrictScalarsHom F
  have hembk_inj : Function.Injective embk := AlgEquiv.restrictScalars_injective F
  have hembk_range (g : G) :
      (∃ σ : Gal(Lm/Fk), embk σ = g) ↔ ∀ x : Fk, g (algebraMap Fk Lm x) = algebraMap Fk Lm x :=
    ⟨fun ⟨σ, hσ⟩ x ↦ hσ ▸ σ.commutes x, fun hg ↦ ⟨{ g with commutes' := hg }, rfl⟩⟩
  have hpow_pk_in_Fk (v : S) (x : Fk) :
      ((τ v) ^ (p ^ k)) (algebraMap Fk Lm x) = algebraMap Fk Lm x := by
    change ((τ v) ^ (p ^ k)) (algebraMap Fm Lm (algebraMap Fk Fm x)) = _
    rw [← AlgEquiv.restrictNormal_commutes ((τ v) ^ (p ^ k)) Fm (algebraMap Fk Fm x),
      show AlgEquiv.restrictNormal (τ v ^ p ^ k) Fm = γm ^ (p ^ k) by
        rw [← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, map_pow, hτ_res]]
    refine congrArg (algebraMap Fm Lm) (Fm.val.injective ?_)
    dsimp only [γm]
    rw [zpLayerCanonicalGen_def, ← map_pow]
    have hfix : (κ.symm (Multiplicative.ofAdd 1)) ^ (p ^ k) ∈ Fk.fixingSubgroup := by
      rw [fixingSubgroup_zpLayer]
      change (κ.symm (Multiplicative.ofAdd 1)) ^ (p ^ k) ∈ zpGaloisLevel p F L k
      rw [mem_zpGaloisLevel_iff_of_equiv p F L κ, map_pow,
        κ.apply_symm_apply, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, Nat.cast_pow]
    exact (AlgEquiv.restrictNormal_commutes _ Fm (algebraMap Fk Fm x)).trans (hfix x)
  have hdiv_pk_of_mem_Fk (v : S) (j : ℕ)
      (hj_fix : ∀ x : Fk, ((τ v) ^ j) (algebraMap Fk Lm x) = algebraMap Fk Lm x) :
      ∃ s : ℕ, j = p ^ k * s := by
    have hγ_fix : ∀ x : Fk, (γm ^ j) (algebraMap Fk Fm x) = algebraMap Fk Fm x := fun x ↦ by
      refine (algebraMap Fm Lm).injective ?_
      have h1 := AlgEquiv.restrictNormal_commutes ((τ v) ^ j) Fm (algebraMap Fk Fm x)
      rw [show AlgEquiv.restrictNormal ((τ v) ^ j) Fm = γm ^ j by
        rw [← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, map_pow, hτ_res]] at h1
      exact h1.trans (hj_fix x)
    have hσ_fix : (κ.symm (Multiplicative.ofAdd 1)) ^ j ∈ Fk.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      have h1 := AlgEquiv.restrictNormal_commutes ((κ.symm (Multiplicative.ofAdd 1)) ^ j) Fm
        (algebraMap Fk Fm ⟨y, hy⟩)
      have h2 : (γm ^ j) (algebraMap Fk Fm ⟨y, hy⟩) =
          ((κ.symm (Multiplicative.ofAdd 1)) ^ j).restrictNormal Fm (algebraMap Fk Fm ⟨y, hy⟩) := by
        dsimp only [γm]
        rw [zpLayerCanonicalGen_def, ← map_pow]
        rfl
      have hval : (algebraMap Fm L) (algebraMap Fk Fm ⟨y, hy⟩) = y := rfl
      rw [hval] at h1
      exact h1.symm.trans ((congrArg Subtype.val (h2.symm.trans (hγ_fix ⟨y, hy⟩))))
    rw [fixingSubgroup_zpLayer] at hσ_fix
    change (κ.symm (Multiplicative.ofAdd 1)) ^ j ∈ zpGaloisLevel p F L k at hσ_fix
    rw [mem_zpGaloisLevel_iff_of_equiv p F L κ, map_pow,
      κ.apply_symm_apply, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at hσ_fix
    rcases hσ_fix with ⟨z, hz⟩
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
    have hmem : (j : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow k) := by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact ⟨z, hz⟩
    rw [RingHom.mem_ker, map_natCast] at hmem
    exact (ZMod.natCast_eq_zero_iff j (p ^ k)).mp hmem
  let Hk' : Subgroup Gal(Lm/Fk) := Hk.comap embk
  have : Hk'.Normal := hHk_norm.comap embk
  let Nk' : Subgroup Gal(Lm/Fk) := jAlg.fieldRange.fixingSubgroup
  have hker_norm_iff (a : Am) :
      a ∈ LinearMap.ker (zpLayerPClassNorm p F L κ hkm) ↔ ∃ σ ∈ Nk', embk σ = ψ a := by
    have : Module.Finite (𝓞 Fk) (𝓞 Fm) := Module.Finite.of_restrictScalars_finite ℤ _ _
    let σa : Gal(Lm/Fk) :=
      { (artin_m (Additive.toMul a.toClass)) with
        commutes' := fun x ↦ (artin_m _).commutes (algebraMap Fk Fm x) }
    rw [LinearMap.mem_ker]
    refine ⟨fun ha0 ↦ ⟨σa, (IntermediateField.mem_fixingSubgroup_iff _ _).mpr ?_, rfl⟩, ?_⟩
    · rintro _ ⟨y, rfl⟩
      have hc0 := congrArg zpLayerPClassGroup.toClass ha0
      rw [zpLayerPClassNorm_toClass, zpLayerPClassGroup.toClass_zero] at hc0
      change artin_m (Additive.toMul a.toClass) (j y) = j y
      rw [artin_apply_lift_eq_relNorm p hLk hLm j hj (Additive.toMul a.toClass) y,
        Additive.ofMul.injective hc0, map_one, AlgEquiv.one_apply]
    · rintro ⟨σ, hσ, hσ_eq⟩
      have hσ_eq' : σ = σa := hembk_inj hσ_eq
      subst hσ_eq'
      have hσ' := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ
      refine zpLayerPClassGroup.ext (Additive.toMul.injective ?_)
      rw [zpLayerPClassNorm_toClass, zpLayerPClassGroup.toClass_zero, toMul_ofMul, toMul_zero]
      apply artin_k.injective
      rw [map_one]
      ext y
      exact jAlg.injective
        ((artin_apply_lift_eq_relNorm p hLk hLm j hj _ y).symm.trans (hσ' (j y) ⟨y, rfl⟩))
  have : IsGalois Fk jAlg.fieldRange := jAlg.equivFieldRange.transfer_galois.mp inferInstance
  have hI_le_Nk' : ∀ v : S, (Qv v).asIdeal.inertia Gal(Lm/Fk) ≤ Nk' := fun v ↦ by
    rw [← isUnramifiedAt_under_iff_inertia_le_fixingSubgroup jAlg.fieldRange (Qv v)]
    let wK' := (Qv v).under (𝓞 jAlg.fieldRange)
    let fOK' : 𝓞 Lk ≃ₐ[𝓞 Fk] 𝓞 jAlg.fieldRange :=
      NumberField.RingOfIntegers.mapAlgEquiv jAlg.equivFieldRange
    let wLk : HeightOneSpectrum (𝓞 Lk) :=
      ⟨wK'.asIdeal.comap fOK'.toRingHom, Ideal.comap_isPrime fOK'.toRingHom wK'.asIdeal,
        (Ideal.comap_mapRingEquiv_eq_bot_iff wK'.asIdeal
          jAlg.equivFieldRange.toRingEquiv).not.mpr wK'.ne_bot⟩
    exact (fOK'.isUnramifiedAt_iff_of_eq_comap rfl).mp (hLk.isUnramifiedAt wLk)
  obtain ⟨σ_u1, hσ_u1_emb⟩ := (hembk_range uk).mpr (hpow_pk_in_Fk v1)
  have hσ_u1_Nk' : σ_u1 ∈ Nk' := hI_le_Nk' v1 (by
    have hm : uk ∈ (Qv v1).asIdeal.inertia G := pow_mem (hτ_mem v1) _
    rw [← hσ_u1_emb] at hm
    exact Ideal.mem_inertia.mpr fun x ↦ Ideal.mem_inertia.mp hm x)
  have hYk_le_ker : Yk ≤ LinearMap.ker (zpLayerPClassNorm p F L κ hkm) := by
    have hWm_le : Wm ≤ Submodule.comap (LinearMap.lsmul ℤ_[p]⟦X⟧ Am (nuSeries p ℤ_[p] 0 k))
        (LinearMap.ker (zpLayerPClassNorm p F L κ hkm)) := by
      refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · rintro _ ⟨b, -, rfl⟩
        refine Submodule.mem_comap.mpr ?_
        have heq : nuSeries p ℤ_[p] 0 k • ((PowerSeries.X : ℤ_[p]⟦X⟧) • b) =
            omegaSeries p ℤ_[p] k • b := by
          rw [← mul_smul, ← omegaSeries_zero p ℤ_[p],
            nuSeries_mul_omegaSeries p ℤ_[p] (Nat.zero_le k)]
        change nuSeries p ℤ_[p] 0 k • ((PowerSeries.X : ℤ_[p]⟦X⟧) • b) ∈
          LinearMap.ker (zpLayerPClassNorm p F L κ hkm)
        rw [heq, hker_norm_iff]
        let σb : Gal(Lm/Fk) :=
          { (artin_m (Additive.toMul b.toClass)) with
            commutes' := fun x ↦
              (artin_m (Additive.toMul b.toClass)).commutes (algebraMap Fk Fm x) }
        refine ⟨σ_u1 * σb * σ_u1⁻¹ * σb⁻¹, ?_, ?_⟩
        · dsimp only [Nk']
          rw [← jAlg.ker_restrictNormalHom, MonoidHom.mem_ker, map_mul, map_inv, map_mul,
            map_mul, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
          exact IsMulCommutative.is_comm.comm _ _
        · rw [map_mul, map_inv, map_mul, map_mul, map_inv, hσ_u1_emb]
          change uk * ψ b * uk⁻¹ * (ψ b)⁻¹ = ψ (omegaSeries p ℤ_[p] k • b)
          have hc : uk * ψ b * uk⁻¹ = ψ (((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ k)) • b) := by
            simpa using huk_conj 1 b
          rw [hc, ← hψ_neg, ← hψ_add, omegaSeries_eq_one_add_X_pow_sub_one, sub_smul, one_smul]
          congr 1
          abel
      · rintro _ ⟨v, rfl⟩
        refine Submodule.mem_comap.mpr ?_
        change nuSeries p ℤ_[p] 0 k • a_S v ∈
          LinearMap.ker (zpLayerPClassNorm p F L κ hkm)
        rw [hker_norm_iff]
        obtain ⟨σv, hσv_emb⟩ := (hembk_range ((τ v) ^ (p ^ k))).mpr (hpow_pk_in_Fk v)
        have hσv_Nk' : σv ∈ Nk' := hI_le_Nk' v (by
          have hm : (τ v) ^ (p ^ k) ∈ (Qv v).asIdeal.inertia G := pow_mem (hτ_mem v) _
          rw [← hσv_emb] at hm
          exact Ideal.mem_inertia.mpr fun x ↦ Ideal.mem_inertia.mp hm x)
        refine ⟨σv * σ_u1⁻¹, mul_mem hσv_Nk' (inv_mem hσ_u1_Nk'), ?_⟩
        rw [map_mul, map_inv, hσv_emb, hσ_u1_emb, hτ_pow v (p ^ k),
          show (∑ i ∈ Finset.range (p ^ k), (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ i) =
            nuSeries p ℤ_[p] 0 k by
            simpa using (nuSeries_eq_sum_one_add_X_pow p ℤ_[p] (Nat.zero_le k)).symm]
        exact mul_inv_cancel_right _ uk
    rintro _ ⟨w, hw, rfl⟩
    exact hWm_le hw
  have hker_le_Yk : LinearMap.ker (zpLayerPClassNorm p F L κ hkm) ≤ Yk := by
    have hσ_u1_Hk' : σ_u1 ∈ Hk' := Subgroup.mem_comap.mpr
      (((congrArg (· * (τ v1 ^ p ^ k) ^ 1) hψ_zero).trans
        ((one_mul _).trans ((pow_one _).trans hσ_u1_emb.symm))) ▸ hmem_Hk_mk 0 Yk.zero_mem 1)
    have hGk_decomp : ∀ σ : Gal(Lm/Fk), ∃ (σb : Gal(Lm/Fm)) (r : ℕ),
        σ = (σb.restrictScalars Fk) * σ_u1 ^ r := fun σ ↦ by
      obtain ⟨b, j, hj⟩ := hG_decomp (embk σ)
      have hj_fix (x : Fk) : ((τ v1) ^ j) (algebraMap Fk Lm x) = algebraMap Fk Lm x := by
        have h1 : (τ v1) ^ j = (ψ b)⁻¹ * embk σ := by rw [hj, inv_mul_cancel_left]
        rw [h1]
        change (ψ b).symm (σ (algebraMap Fk Lm x)) = algebraMap Fk Lm x
        rw [σ.commutes]
        exact (artin_m (Additive.toMul b.toClass)).symm.commutes (algebraMap Fk Fm x)
      obtain ⟨r, rfl⟩ := hdiv_pk_of_mem_Fk v1 j hj_fix
      refine ⟨artin_m (Additive.toMul b.toClass), r, hembk_inj ?_⟩
      rw [map_mul, map_pow, hσ_u1_emb, hj, pow_mul]
      rfl
    have : IsUnramifiedAtInfinitePlaces Fk Lm := IsUnramifiedAtInfinitePlaces.top F Fk Lm
    have hdegLm : Module.finrank Fk Lm =
        p ^ (m - k + padicValNat p (NumberField.classNumber Fm)) := by
      have : FiniteDimensional Fm Lm := Module.Finite.of_restrictScalars_finite ℚ Fm Lm
      have : FiniteDimensional Fk Fm := FiniteDimensional.right F Fk Fm
      have hd2 := Module.finrank_mul_finrank Fk Fm Lm
      have hd3 := Module.finrank_mul_finrank F Fk Fm
      rw [finrank_zpLayer, finrank_zpLayer] at hd3
      have hrel : Module.finrank Fk Fm = p ^ (m - k) :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos k)
          (hd3.trans (by rw [← pow_add, Nat.add_sub_of_le hkm]))
      rw [hrel, hLm.finrank_eq, ← pow_add] at hd2
      exact hd2.symm
    have hI_le_Hk' (Q : HeightOneSpectrum (𝓞 Lm)) : Q.asIdeal.inertia Gal(Lm/Fk) ≤ Hk' := by
      intro σ hσ
      change embk σ ∈ Hk
      have hg_I : embk σ ∈ Q.asIdeal.inertia G :=
        Ideal.mem_inertia.mpr fun x ↦ Ideal.mem_inertia.mp hσ x
      let vF : HeightOneSpectrum (𝓞 F) := Q.under (𝓞 F)
      have : Module.Finite (𝓞 F) (𝓞 Lm) := Module.Finite.of_restrictScalars_finite ℤ _ _
      have : IsGaloisGroup G (𝓞 F) (𝓞 Lm) :=
        IsGaloisGroup.of_isIntegralClosure_tower _ ℤ ℚ F Lm _ _
      have : Q.asIdeal.IsMaximal := Q.isMaximal
      by_cases hvS : vF ∈ S
      · let v : S := ⟨vF, hvS⟩
        have : Q.asIdeal.LiesOver v.1.asIdeal := Ideal.LiesOver.mk rfl
        have : (Qv v).asIdeal.LiesOver v.1.asIdeal := hQv_over v
        obtain ⟨δ, hδ⟩ :=
          Ideal.exists_smul_eq_of_isGaloisGroup v.1.asIdeal (Qv v).asIdeal Q.asIdeal G
        rw [← hδ, Ideal.mem_inertia_pointwise_smul_iff, hQv_zp v] at hg_I
        obtain ⟨s0, hs0⟩ := Subgroup.mem_zpowers_iff.mp hg_I
        let j : ℕ := (s0 % (p ^ m : ℕ)).toNat
        have hj_mod : (j : ℤ) = s0 % (p ^ m : ℕ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg s0
            (Nat.cast_ne_zero.mpr (pow_ne_zero m hp.out.ne_zero)))
        have hord_τv : orderOf (τ v) = p ^ m := (orderOf_eq_iff (pow_pos hp.out.pos m)).mpr
          ⟨hτ_pm_one v, fun r hr_lt hr_pos hr1 ↦ absurd (Nat.le_of_dvd hr_pos
            (hord_γm ▸ orderOf_dvd_of_pow_eq_one (by
              dsimp only [γm]
              rw [← hτ_res v, ← map_pow, hr1, map_one]))) (not_le.mpr hr_lt)⟩
        have hτj : (τ v) ^ j = δ⁻¹ * embk σ * δ := by
          rw [← zpow_natCast, hj_mod, ← hord_τv, zpow_mod_orderOf, hs0]
        have hj_fix (x : Fk) : ((τ v) ^ j) (algebraMap Fk Lm x) = algebraMap Fk Lm x := by
          let ιFk : Fk →ₐ[F] Lm := IsScalarTower.toAlgHom F Fk Lm
          have hδx : δ (algebraMap Fk Lm x) = algebraMap Fk Lm (ιFk.restrictNormalHom δ x) :=
            (ιFk.restrictNormalHom_commutes δ x).symm
          rw [hτj]
          change δ.symm (σ (δ (algebraMap Fk Lm x))) = algebraMap Fk Lm x
          rw [hδx, σ.commutes, ← hδx, δ.symm_apply_apply]
        obtain ⟨s, hs⟩ := hdiv_pk_of_mem_Fk v j hj_fix
        have hτ_pk_Hk : (τ v) ^ (p ^ k) ∈ Hk := by
          rw [hτ_pow v (p ^ k), show (∑ i ∈ Finset.range (p ^ k), (1 + PowerSeries.X :
              ℤ_[p]⟦X⟧) ^ i) = nuSeries p ℤ_[p] 0 k by
            simpa using (nuSeries_eq_sum_one_add_X_pow p ℤ_[p] (Nat.zero_le k)).symm]
          simpa [pow_one] using hmem_Hk_mk _ (hnu_a_mem v) 1
        have hconj_Hk : δ⁻¹ * embk σ * δ ∈ Hk := hτj.symm ▸ hs ▸ pow_mul (τ v) (p ^ k) s ▸
          pow_mem hτ_pk_Hk s
        have hback := hHk_norm.conj_mem _ hconj_Hk δ
        have hgrp : δ * (δ⁻¹ * embk σ * δ) * δ⁻¹ = embk σ := by group
        rwa [hgrp] at hback
      · have hbot := inertia_eq_bot_of_unramified_tower (F := F) (Fm := Fm) Q
          (hur m (Q.under (𝓞 Fm)) hvS) (hLm.isUnramifiedAt Q)
        exact (Subgroup.mem_bot.mp (hbot ▸ hg_I)) ▸ Hk.one_mem
    have hNk'_le_Hk' : Nk' ≤ Hk' := fixingSubgroup_le_of_normal_inertia_le hLk jAlg hdegLm
      Hk' σ_u1 hσ_u1_Hk' hGk_decomp hI_le_Hk'
    exact fun a ha ↦ let ⟨σ, hσ, hσ_eq⟩ := (hker_norm_iff a).mp ha
      (hψ_mem_Hk_iff a).mp (hσ_eq ▸ hNk'_le_Hk' hσ)
  exact le_antisymm hker_le_Yk hYk_le_ker

/-- **Relative norm kernel formula in a totally ramified $\mathbb{Z}_p$-tower**
(Washington, §13.3): $\ker(N_{m, k}) = \nu_{p, 0, k}(X) \cdot \ker(N_{m, 0})$. -/
theorem ker_zpLayerPClassNorm_eq_nuSeries_smul (p : ℕ) [Fact p.Prime] (F L : Type*) [Field F]
    [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p]) {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : S.Nonempty) (hinf : ∀ n : ℕ, IsUnramifiedAtInfinitePlaces F (zpLayer p F L n))
    (hur : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L n))),
      w.under (𝓞 F) ∉ S → Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal)
    (htot : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L n))),
      w.under (𝓞 F) ∈ S → w.asIdeal.ramificationIdx (𝓞 F) = p ^ n)
    {k m : ℕ} (hkm : k ≤ m) :
    LinearMap.ker (zpLayerPClassNorm p F L κ hkm) =
      nuSeries p ℤ_[p] 0 k • LinearMap.ker (zpLayerPClassNorm p F L κ (Nat.zero_le m)) := by
  obtain ⟨a_S, hker⟩ := ker_zpLayerPClassNorm_aux p F L κ hS hinf hur htot m
  have h0 := hker (Nat.zero_le m)
  rw [nuSeries_self, one_smul] at h0
  rw [hker hkm, h0]

/-- **Uniform $\mathbb{Z}_p\llbracket X \rrbracket$-generator bound in a totally ramified
$\mathbb{Z}_p$-tower**: every layer $A_m$ is generated over $\Lambda$ by $d$ elements. -/
theorem exists_fin_span_zpLayerPClassGroup_eq_top (p : ℕ) [Fact p.Prime] (F L : Type*)
    [Field F] [NumberField F] [Field L] [Algebra F L] [IsZpExtension p F L]
    (κ : Gal(L/F) ≃ₜ* Multiplicative ℤ_[p])
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : S.Nonempty)
    (hinf : ∀ n : ℕ, IsUnramifiedAtInfinitePlaces F (zpLayer p F L n))
    (hur : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L n))),
      w.under (𝓞 F) ∉ S → Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal)
    (htot : ∀ (n : ℕ) (w : HeightOneSpectrum (𝓞 (zpLayer p F L n))),
      w.under (𝓞 F) ∈ S → w.asIdeal.ramificationIdx (𝓞 F) = p ^ n) :
    ∃ d : ℕ, ∀ m : ℕ, ∃ f : Fin d → zpLayerPClassGroup p F L κ m,
      Submodule.span ℤ_[p]⟦X⟧ (Set.range f) = ⊤ := by
  let d0 := Nat.card (zpLayerPClassGroup p F L κ 0)
  refine ⟨S.card + d0, fun m ↦ ?_⟩
  obtain ⟨a_S, hker⟩ := ker_zpLayerPClassNorm_aux p F L κ hS hinf hur htot m
  have h0 := hker (Nat.zero_le m)
  rw [nuSeries_self, one_smul] at h0
  have hsurj0 := surjective_zpLayerPClassNorm p F L κ hS hinf htot (Nat.zero_le m)
  have : Finite (zpLayerPClassGroup p F L κ 0) := finite_zpLayerPClassGroup p F L κ 0
  let eS : S ≃ Fin S.card := S.equivFin
  let e0 : zpLayerPClassGroup p F L κ 0 ≃ Fin d0 := Finite.equivFin _
  let f : Fin (S.card + d0) → zpLayerPClassGroup p F L κ m :=
    Fin.addCases (fun i ↦ a_S (eS.symm i)) (fun j ↦ (hsurj0 (e0.symm j)).choose)
  have : Finite (zpLayerPClassGroup p F L κ m) := finite_zpLayerPClassGroup p F L κ m
  have : Module.Finite ℤ_[p]⟦X⟧ (zpLayerPClassGroup p F L κ m) := Module.Finite.of_finite
  refine ⟨f, eq_top_of_sup_smul_top_eq_top
    ((PowerSeries.constantCoeff_X (R := ℤ_[p])).symm ▸ (IsLocalRing.maximalIdeal ℤ_[p]).zero_mem)
    (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  let j0 := e0 (zpLayerPClassNorm p F L κ (Nat.zero_le m) x)
  let x0 := (hsurj0 (e0.symm j0)).choose
  have hx0_mem : x0 ∈ Submodule.span ℤ_[p]⟦X⟧ (Set.range f) :=
    Submodule.subset_span ⟨Fin.natAdd S.card j0, by simp [f, x0]⟩
  have hdiff_ker : x - x0 ∈ LinearMap.ker (zpLayerPClassNorm p F L κ (Nat.zero_le m)) := by
    rw [LinearMap.mem_ker, map_sub, (hsurj0 (e0.symm j0)).choose_spec, e0.symm_apply_apply,
      sub_self]
  rw [h0] at hdiff_ker
  have ha_le : Submodule.span ℤ_[p]⟦X⟧ (Set.range a_S) ≤ Submodule.span ℤ_[p]⟦X⟧ (Set.range f) :=
    Submodule.span_mono fun _ ⟨v, hv⟩ ↦ hv ▸ ⟨Fin.castAdd d0 (eS v), by simp [f]⟩
  have hdiff_mem : x - x0 ∈ Submodule.span ℤ_[p]⟦X⟧ (Set.range f) ⊔
      (PowerSeries.X : ℤ_[p]⟦X⟧) • ⊤ := by
    rw [sup_comm]
    exact sup_le_sup_left ha_le _ hdiff_ker
  rw [← add_sub_cancel x0 x]
  exact add_mem (Submodule.mem_sup_left hx0_mem) hdiff_mem

end TotallyRamifiedNormKernel

end PaperLib.NumberTheory.Iwasawa
