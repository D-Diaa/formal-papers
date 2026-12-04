/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LocalWittTransporters

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.NumberTheory.NumberField.Discriminant.Ramification
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Tame
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.GaloisAction
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Units
import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Inert Local Orthogonal Fibers and Split Semilocal Idempotents

Building on `LocalWittTransporters` and following Jacobowitz (*Amer. J. Math.* **84** (1962),
441–465), Shimura (CBMS **93**, 1997, §17), and Gan–Hanke–Yu (*Publ. Math. IHÉS* **93** (2001),
149–196), this module establishes `localInertProj_equivariant`,
`localInertProj_properties`, `natCard_inertLocalFiber_even`, `natCard_inertLocalFiber_odd`,
and the split semilocal idempotents `(splitXiFst, splitXiSnd, splitIdempFst, splitIdempSnd)` (`0`
megatheorems).

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing
  GenusInvariance
  AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual QuasiDualGenus
  LocalFiberCounts InertLatticeProjection InertFiberCounts InertCongruenceCounts
  SplitCongruenceCounts LocalCongruenceCounts UnitLatticeSplitting SemilocalFiberLattices
  LocalWittTransporters
open scoped AdicCompletionExtension Matrix NumberField Pointwise TensorProduct ValuativeRel
  WithZero nonZeroDivisors AdicLatticeGluing GenusInvariance AdicHermitianGenus HermitianWittHasse
  LevelGenusMass QuasiSelfDual QuasiDualGenus LocalFiberCounts InertLatticeProjection
  InertFiberCounts InertCongruenceCounts SplitCongruenceCounts LocalCongruenceCounts
  UnitLatticeSplitting SemilocalFiberLattices LocalWittTransporters

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.SplitFiberLattices
section NonSplitFullnessEquiv

/-- Fullness of an `𝓞 E`-stable `R_𝔭`-submodule `Λ` is equivalent to `IsFullLocal` on
`toNonsplitSubmodule ... Λ`. -/
theorem full_local_iff_isFullLocal {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup U] [Module E U] [FiniteDimensional E U] [Module F U] [IsScalarTower F E U]
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] U)}
    (hOE : ∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] U), z ∈ Λ →
      (((LinearMap.lsmul E U (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) z ∈ Λ) :
    (Submodule.span (𝔭.adicCompletion F) (Λ : Set (𝔭.adicCompletion F ⊗[F] U)) = ⊤ ∧
      Module.Finite (𝔭.adicCompletionIntegers F) Λ) ↔
    IsFullLocal (Q.adicCompletion E) (toNonsplitSubmodule (V := U) hσ hcard1 Q Λ hOE) := by
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  let K₁ := Q.adicCompletion E
  let R₁ := Q.adicCompletionIntegers E
  let eU := nonsplitVecEquiv (V := U) hσ hcard1 Q
  let Λ₁ := toNonsplitSubmodule (V := U) hσ hcard1 Q Λ hOE
  constructor
  · rintro ⟨hspan, hfin⟩
    have hsp₁ : Submodule.span K₁ (Λ₁ : Set (K₁ ⊗[E] U)) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro x
      have hz : eU.symm x ∈ Submodule.span K₀ (Λ : Set (K₀ ⊗[F] U)) := hspan ▸ Submodule.mem_top
      have hmap : ∀ z ∈ Submodule.span K₀ (Λ : Set (K₀ ⊗[F] U)),
          eU z ∈ Submodule.span K₁ (Λ₁ : Set (K₁ ⊗[E] U)) := fun z hz₀ ↦ by
        induction hz₀ using Submodule.span_induction with
        | mem w hw =>
          exact Submodule.subset_span
            ((mem_toNonsplitSubmodule_iff hσ hcard1 Q hOE).mpr ⟨w, hw, rfl⟩)
        | zero =>
          rw [map_zero]
          exact Submodule.zero_mem _
        | add _ _ _ _ h₁ h₂ =>
          rw [map_add]
          exact Submodule.add_mem _ h₁ h₂
        | smul c₀ w _ ih =>
          rw [eU.map_smul, ← IsScalarTower.algebraMap_smul K₁ c₀]
          exact Submodule.smul_mem _ (algebraMap K₀ K₁ c₀) ih
      simpa only [eU.apply_symm_apply] using hmap (eU.symm x) hz
    obtain ⟨m, w, hw_span⟩ := Module.Finite.exists_fin (R := R₀) (M := Λ)
    have hle : Λ₁ ≤ Submodule.span R₁ (Set.range fun i : Fin m ↦ eU (w i).1) := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q hOE).mp hx
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (hw_span ▸ Submodule.mem_top : (⟨z, hz⟩ : Λ) ∈ _)
      have hz_eq : ∑ i ∈ c.support, c i • (w i).1 = z := by
        simpa only [Finsupp.sum, Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hc
      rw [← hz_eq, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hcoe : algebraMap K₀ K₁ (c i : K₀) = (algebraMap R₀ R₁ (c i) : K₁) := by
        rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
          HeightOneSpectrum.coe_adicCompletionIntegersExtension,
          HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
      change eU ((c i : K₀) • (w i).1) ∈ _
      rw [eU.map_smul, ← IsScalarTower.algebraMap_smul K₁ (c i : K₀), hcoe]
      exact Submodule.smul_mem _ (algebraMap R₀ R₁ (c i)) (Submodule.subset_span ⟨i, rfl⟩)
    have heq_sp : Λ₁ = Submodule.span R₁ (Set.range fun i : Fin m ↦ eU (w i).1) :=
      le_antisymm hle (Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact (mem_toNonsplitSubmodule_iff hσ hcard1 Q hOE).mpr ⟨(w i).1, (w i).2, rfl⟩))
    refine ⟨hsp₁, ?_⟩
    change Module.Finite R₁ Λ₁
    rw [heq_sp]
    exact Module.Finite.span_of_finite R₁ (Set.finite_range _)
  · rintro ⟨hsp₁, hfin₁⟩
    have : FiniteDimensional F E := Module.finite_of_finrank_pos
      (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]
          omega)
    have : Module.Finite (𝓞 F) (𝓞 E) :=
      IsIntegralClosure.finite (𝓞 F) F E (𝓞 E)
    obtain ⟨k_r, r_gen, hr_span⟩ := Module.Finite.exists_fin (R := 𝓞 F) (M := 𝓞 E)
    obtain ⟨m, w₁, hw₁_span⟩ := Module.Finite.exists_fin (R := R₁) (M := Λ₁)
    choose z_gen hz_gen_mem hz_gen_eq using fun i : Fin m ↦
      (mem_toNonsplitSubmodule_iff hσ hcard1 Q hOE).mp (w₁ i).2
    let actE : 𝓞 E → (K₀ ⊗[F] U) →ₗ[K₀] (K₀ ⊗[F] U) := fun r ↦
      ((LinearMap.lsmul E U (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange K₀
    let genFn : Fin m × Fin k_r → K₀ ⊗[F] U := fun p ↦ actE (r_gen p.2) (z_gen p.1)
    have hgen_mem : ∀ p, genFn p ∈ Λ := fun p ↦ hOE (r_gen p.2) (z_gen p.1) (hz_gen_mem p.1)
    have hΛ_le : Λ ≤ Submodule.span R₀ (Set.range genFn) := by
      intro z hz
      have hez : eU z ∈ Λ₁ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q hOE).mpr ⟨z, hz, rfl⟩
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (hw₁_span ▸ Submodule.mem_top : (⟨eU z, hez⟩ : Λ₁) ∈ _)
      have hez_eq : ∑ i ∈ c.support, c i • (w₁ i).1 = eU z := by
        simpa [Finsupp.sum] using congrArg Subtype.val hc
      have hterm : ∀ i : Fin m, ∀ r₁ : R₁,
          eU.symm (r₁ • (w₁ i).1) ∈ Submodule.span R₀ (Set.range genFn) := by
        intro i r₁
        classical
        let wQ : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal} :=
          ⟨Q, inferInstance⟩
        have hgen_t : ∀ t₀ : R₀ ⊗[𝓞 F] 𝓞 E,
            eU.symm (((𝔭.adicCompletionSemilocalEquiv F (𝓞 E) E)
              (𝔭.adicCompletionIntegersSemilocalToField F (𝓞 E) E t₀) wQ) • eU (z_gen i)) ∈
              Submodule.span R₀ (Set.range genFn) := by
          intro t₀
          induction t₀ using TensorProduct.inductionOn with
          | add t₁ t₂ ih₁ ih₂ =>
            rw [map_add, map_add, Pi.add_apply, add_smul, map_add]
            exact Submodule.add_mem _ ih₁ ih₂
          | tmul c₀ r =>
            rw [HeightOneSpectrum.adicCompletionIntegersSemilocalToField_tmul,
              HeightOneSpectrum.adicCompletionSemilocalEquiv_tmul, mul_smul,
              ← nonsplitVecEquiv_actE, IsScalarTower.algebraMap_smul K₁ (c₀ : K₀),
              ← eU.map_smul, eU.symm_apply_apply]
            obtain ⟨d_f, hd_f⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
              (hr_span ▸ Submodule.mem_top : r ∈ _)
            have hr_eq : ∑ j ∈ d_f.support, d_f j • r_gen j = r := by simpa [Finsupp.sum] using hd_f
            have hact_sum : actE r (z_gen i) =
                ∑ j ∈ d_f.support, (algebraMap (𝓞 F) R₀ (d_f j) : K₀) • genFn (i, j) := by
              rw [← hr_eq]
              have hlin : ∀ s : Finset (Fin k_r),
                  actE (∑ j ∈ s, d_f j • r_gen j) (z_gen i) =
                    ∑ j ∈ s, (algebraMap (𝓞 F) R₀ (d_f j) : K₀) • actE (r_gen j) (z_gen i) := by
                intro s
                induction s using Finset.induction_on with
                | empty =>
                  rw [Finset.sum_empty, Finset.sum_empty]
                  set w₀ := z_gen i
                  induction w₀ using TensorProduct.inductionOn with
                  | add a b iha ihb => rw [map_add, iha, ihb, add_zero]
                  | tmul k u =>
                    dsimp only [actE]
                    rw [LinearMap.baseChange_tmul]
                    change k ⊗ₜ[F] (algebraMap (𝓞 E) E 0 • u) = 0
                    rw [map_zero, zero_smul, TensorProduct.tmul_zero]
                | insert j₀ s₀ hnot ihs =>
                  rw [Finset.sum_insert hnot, Finset.sum_insert hnot, ← ihs]
                  have hadd : ∀ w : K₀ ⊗[F] U,
                      actE (d_f j₀ • r_gen j₀ + ∑ j ∈ s₀, d_f j • r_gen j) w =
                        (algebraMap (𝓞 F) R₀ (d_f j₀) : K₀) • actE (r_gen j₀) w +
                          actE (∑ j ∈ s₀, d_f j • r_gen j) w := fun w ↦ by
                    induction w using TensorProduct.inductionOn with
                    | add a b iha ihb =>
                      rw [map_add, iha, ihb, map_add, smul_add, map_add]
                      abel
                    | tmul k u =>
                      dsimp only [actE]
                      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
                        LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars,
                        LinearMap.coe_restrictScalars, LinearMap.coe_restrictScalars,
                        LinearMap.lsmul_apply, LinearMap.lsmul_apply, LinearMap.lsmul_apply]
                      have hcoed : algebraMap F K₀ (algebraMap (𝓞 F) F (d_f j₀)) =
                          (algebraMap (𝓞 F) R₀ (d_f j₀) : K₀) :=
                        𝔭.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers (d_f j₀)
                      rw [map_add, add_smul, TensorProduct.tmul_add, Algebra.smul_def, map_mul,
                        mul_smul, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
                        IsScalarTower.algebraMap_apply (𝓞 F) F E, algebraMap_smul E,
                        ← TensorProduct.smul_tmul, Algebra.smul_def,
                        hcoed, ← smul_eq_mul, ← TensorProduct.smul_tmul']
                  exact hadd (z_gen i)
              exact hlin d_f.support
            change (c₀ : K₀) • actE r (z_gen i) ∈ _
            rw [hact_sum, Finset.smul_sum]
            refine Submodule.sum_mem _ fun j _ ↦ ?_
            have hmul_smul : (c₀ : K₀) • ((algebraMap (𝓞 F) R₀ (d_f j) : K₀) • genFn (i, j)) =
                (c₀ * algebraMap (𝓞 F) R₀ (d_f j)) • genFn (i, j) := by
              change (c₀ : K₀) • ((algebraMap (𝓞 F) R₀ (d_f j) : K₀) • genFn (i, j)) =
                ((c₀ : K₀) * (algebraMap (𝓞 F) R₀ (d_f j) : K₀)) • genFn (i, j)
              rw [mul_smul]
            rw [hmul_smul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
        obtain ⟨t₀, ht₀⟩ := (𝔭.adicCompletionIntegersSemilocalEquiv F (𝓞 E) E).surjective (Pi.single
          wQ r₁)
        have hr₁_val : (r₁ : K₁) = ((𝔭.adicCompletionSemilocalEquiv F (𝓞 E) E)
            (𝔭.adicCompletionIntegersSemilocalToField F (𝓞 E) E t₀)) wQ := by
          have hc₀ := congrFun ((𝔭.adicCompletionIntegersSemilocalEquiv_fieldCompatibility (K := F)
            (B := 𝓞 E) (L := E)) t₀) wQ
          rw [ht₀, Pi.single_eq_same] at hc₀
          exact hc₀.symm
        change eU.symm ((r₁ : K₁) • (w₁ i).1) ∈ _
        rw [hr₁_val, ← hz_gen_eq i]
        exact hgen_t t₀
      have hz_sum : z = ∑ i ∈ c.support, eU.symm (c i • (w₁ i).1) := by
        apply eU.injective
        rw [← hez_eq, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (eU.apply_symm_apply _).symm
      rw [hz_sum]
      exact Submodule.sum_mem _ fun i _ ↦ hterm i (c i)
    have hΛ_eq : Λ = Submodule.span R₀ (Set.range genFn) :=
      le_antisymm hΛ_le (Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩
                                                   exact hgen_mem p))
    have hfin₀ : Module.Finite R₀ Λ := by
      rw [hΛ_eq]
      exact Module.Finite.span_of_finite R₀ (Set.finite_range _)
    refine ⟨?_, hfin₀⟩
    rw [Submodule.eq_top_iff']
    intro z
    have hez : eU z ∈ Submodule.span K₁ (Λ₁ : Set (K₁ ⊗[E] U)) := hsp₁ ▸ Submodule.mem_top
    have hback : ∀ x ∈ Submodule.span K₁ (Λ₁ : Set (K₁ ⊗[E] U)),
        eU.symm x ∈ Submodule.span K₀ (Λ : Set (K₀ ⊗[F] U)) := fun x hx₀ ↦ by
      induction hx₀ using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, hw, heq⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q hOE).mp hy
        have hy_eq : eU.symm y = w := eU.injective (by rw [eU.apply_symm_apply]
                                                       exact heq.symm)
        rw [hy_eq]
        exact Submodule.subset_span hw
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        rw [map_add]
        exact Submodule.add_mem _ h₁ h₂
      | smul k₁ y _ ihy =>
        have hξ_mem : ∀ ξ : K₀ ⊗[F] E,
            eU.symm (((𝔭.adicCompletionSemilocalEquiv F (𝓞 E) E ξ) ⟨Q, inferInstance⟩) • y) ∈
              Submodule.span K₀ (Λ : Set (K₀ ⊗[F] U)) := by
          intro ξ
          induction ξ using TensorProduct.inductionOn with
          | add ξ₁ ξ₂ ih₁ ih₂ =>
            rw [map_add, Pi.add_apply, add_smul, map_add]
            exact Submodule.add_mem _ ih₁ ih₂
          | tmul c₀ a =>
            rw [HeightOneSpectrum.adicCompletionSemilocalEquiv_tmul, mul_smul,
              IsScalarTower.algebraMap_smul K₁ c₀,
              eU.symm.map_smul]
            refine Submodule.smul_mem _ c₀ ?_
            obtain ⟨⟨r_a, s_a, d_a, hd_a, hsd_a⟩, hr_a_eq⟩ :=
              IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 E) ℤ⁰) a
            have hd_ne : (d_a : K₁) ≠ 0 :=
              Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd_a)
            have ha_eq : algebraMap E K₁ a =
                algebraMap K₀ K₁ ((d_a : K₀)⁻¹) * algebraMap E K₁ (algebraMap (𝓞 E) E r_a) := by
              have h1 : algebraMap (𝓞 E) E r_a = a * algebraMap (𝓞 E) E s_a := hr_a_eq.symm
              have h2 : algebraMap (𝓞 E) E r_a = (d_a : E) * a := by
                rw [h1, ← hsd_a, ← IsScalarTower.algebraMap_apply ℤ (𝓞 E) E, eq_intCast, mul_comm]
              rw [h2, map_mul, map_inv₀, map_intCast, map_intCast, ← mul_assoc,
                inv_mul_cancel₀ hd_ne, one_mul]
            rw [ha_eq, mul_smul, IsScalarTower.algebraMap_smul K₁ ((d_a : K₀)⁻¹),
              eU.symm.map_smul]
            refine Submodule.smul_mem _ ((d_a : K₀)⁻¹) ?_
            have hact_sp : ∀ u₀ ∈ Submodule.span K₀ (Λ : Set (K₀ ⊗[F] U)),
                actE r_a u₀ ∈ Submodule.span K₀ (Λ : Set (K₀ ⊗[F] U)) := fun u₀ hu₀ ↦ by
              induction hu₀ using Submodule.span_induction with
              | mem v₀ hv₀ => exact Submodule.subset_span (hOE r_a v₀ hv₀)
              | zero =>
                rw [map_zero]
                exact Submodule.zero_mem _
              | add _ _ _ _ h₁ h₂ =>
                rw [map_add]
                exact Submodule.add_mem _ h₁ h₂
              | smul k u₁ _ ihu =>
                rw [LinearMap.map_smul]
                exact Submodule.smul_mem _ k ihu
            have heq_act : eU.symm (algebraMap E K₁ (algebraMap (𝓞 E) E r_a) • y) =
                actE r_a (eU.symm y) := by
              apply eU.injective
              rw [eU.apply_symm_apply, nonsplitVecEquiv_actE, eU.apply_symm_apply]
            rw [heq_act]
            exact hact_sp (eU.symm y) ihy
        obtain ⟨ξ, hξ⟩ : ∃ ξ : K₀ ⊗[F] E,
            (𝔭.adicCompletionSemilocalEquiv F (𝓞 E) E ξ) ⟨Q, inferInstance⟩ = k₁ := by
          classical
          let wQ : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver 𝔭.asIdeal} :=
            ⟨Q, inferInstance⟩
          exact ⟨(𝔭.adicCompletionSemilocalEquiv F (𝓞 E) E).symm (Pi.single wQ k₁),
            by rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same]⟩
        rw [← hξ]
        exact hξ_mem ξ
    simpa only [eU.symm_apply_apply] using hback (eU z) hez

end NonSplitFullnessEquiv


/-! ### 1. Inert Local Orthogonal Projections and Fiber Cardinalities -/

section InertLocalFibers

/-- Canonical prime `Q` of `𝓞 E` chosen above `𝔭`. -/
@[expose]
def inertCanonQ {F E : Type*} [Field F]
    [Field E] [Algebra F E] (𝔭 : HeightOneSpectrum (𝓞 F)) :
    HeightOneSpectrum (𝓞 E) :=
  (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) 𝔭).choose

/-- `inertCanonQ 𝔭` contracts to `𝔭` under `HeightOneSpectrum.under (𝓞 F)`. -/
@[scoped simp]
theorem inertCanonQ_under {F E : Type*} [Field F]
    [Field E] [Algebra F E] (𝔭 : HeightOneSpectrum (𝓞 F)) :
    (inertCanonQ (F := F) (E := E) 𝔭).under (𝓞 F) = 𝔭 :=
  (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) 𝔭).choose_spec

/-- `inertCanonQ 𝔭` lies over `𝔭`. -/
theorem inertCanonQ_liesOver {F E : Type*} [Field F]
    [Field E] [Algebra F E] (𝔭 : HeightOneSpectrum (𝓞 F)) :
    (inertCanonQ (F := F) (E := E) 𝔭).asIdeal.LiesOver 𝔭.asIdeal :=
  HeightOneSpectrum.under_eq_iff_liesOver.mp
    (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) 𝔭).choose_spec

/-- `E_Q`-linear map from `E_Q ⊗[E] orthComplement H v₀` into `orthComplement H₁ w₀`. -/
@[expose]
def inertOrthFwd {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V)
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    (Q.adicCompletion E ⊗[E] orthComplement H v₀) →ₗ[Q.adicCompletion E]
      orthComplement (nonSplitSpace hσ H hcard1 Q)
        (nonsplitVecEquiv (V := V) hσ hcard1 Q ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀)) :=
  let K₁ := Q.adicCompletion E
  LinearMap.liftBaseChange K₁
    { toFun := fun u ↦ ⟨(1 : K₁) ⊗ₜ[E] u.1, by
        rw [mem_orthComplement_iff, nonsplitVecEquiv_tmul, map_one, nonSplitSpace_form_tmul,
          mem_orthComplement_iff.mp u.2, map_zero, mul_zero]⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (TensorProduct.tmul_add 1 u₁.1 u₂.1)
      map_smul' := fun a u ↦ Subtype.ext <| by
        change (1 : K₁) ⊗ₜ[E] (a • u.1) = a • ((1 : K₁) ⊗ₜ[E] u.1)
        rw [← TensorProduct.smul_tmul, ← IsScalarTower.algebraMap_smul K₁ a,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.smul_def, mul_one] }

/-- Canonical `E_Q`-linear isomorphism between `E_Q ⊗[E] orthComplement H v₀` and
`orthComplement (nonSplitSpace ...) (nonsplitVecEquiv ... (1 ⊗ₜ v₀))`. -/
@[expose]
def inertOrthEquiv {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    (Q.adicCompletion E ⊗[E] orthComplement H v₀) ≃ₗ[Q.adicCompletion E]
      orthComplement (nonSplitSpace hσ H hcard1 Q)
        (nonsplitVecEquiv (V := V) hσ hcard1 Q ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀)) :=
  LinearEquiv.ofBijective (inertOrthFwd hσ H v₀ hcard1 Q) (by
    let K₀ := 𝔭.adicCompletion F
    let K₁ := Q.adicCompletion E
    let H₁ := nonSplitSpace hσ H hcard1 Q
    let eV := nonsplitVecEquiv (V := V) hσ hcard1 Q
    let eW := nonsplitVecEquiv (V := orthComplement H v₀) hσ hcard1 Q
    let v₀₁ := eV ((1 : K₀) ⊗ₜ[F] v₀)
    let fwd := inertOrthFwd hσ H v₀ hcard1 Q
    have hcomp_incl : ∀ y : K₀ ⊗[F] orthComplement H v₀,
        (fwd (eW y)).1 = eV (orthInclAdic H v₀ 𝔭 y) := fun y ↦ by
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ ih₁ ih₂ => rw [map_add, map_add, Submodule.coe_add, ih₁, ih₂, map_add, map_add]
      | tmul c₀ u =>
        have h1 := nonsplitVecEquiv_tmul (V := orthComplement H v₀) hσ hcard1 Q c₀ u
        have h2 := nonsplitVecEquiv_tmul (V := V) hσ hcard1 Q c₀ u.1
        change (fwd (nonsplitVecEquiv (V := orthComplement H v₀) hσ hcard1 Q (c₀ ⊗ₜ[F] u))).1 =
          nonsplitVecEquiv (V := V) hσ hcard1 Q (orthInclAdic H v₀ 𝔭 (c₀ ⊗ₜ[F] u))
        rw [h1, orthInclAdic_tmul, h2]
        dsimp only [fwd, inertOrthFwd]
        rw [LinearMap.liftBaseChange_tmul, SetLike.val_smul]
        change (algebraMap K₀ K₁ c₀) • ((1 : K₁) ⊗ₜ[E] u.1) = (algebraMap K₀ K₁ c₀) ⊗ₜ[E] u.1
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hinj : Function.Injective fwd := fun x₁ x₂ h ↦ by
      apply eW.symm.injective
      rw [← orthProjAdic_comp_orthInclAdic H v₀ hv₀ 𝔭 (eW.symm x₁),
        ← orthProjAdic_comp_orthInclAdic H v₀ hv₀ 𝔭 (eW.symm x₂)]
      congr 1
      apply eV.injective
      rw [← hcomp_incl, ← hcomp_incl, eW.apply_symm_apply, eW.apply_symm_apply, h]
    have hv₀₁_ne : H₁.form v₀₁ v₀₁ ≠ 0 := by
      dsimp [v₀₁, eV]
      rw [nonsplitVecEquiv_tmul, map_one, nonSplitSpace_form_tmul, map_one, one_mul, one_mul]
      exact (map_ne_zero (algebraMap E K₁)).mpr hv₀
    have hdim : Module.finrank K₁ (K₁ ⊗[E] orthComplement H v₀) =
        Module.finrank K₁ (orthComplement H₁ v₀₁) := by
      have h1 := finrank_orthComplement_add_one H hv₀
      have h2 := finrank_orthComplement_add_one H₁ hv₀₁_ne
      change Module.finrank K₁ (orthComplement H₁ v₀₁) + 1 =
        Module.finrank K₁ (K₁ ⊗[E] V) at h2
      rw [Module.finrank_baseChange] at h2 ⊢
      omega
    have : FiniteDimensional K₁ (K₁ ⊗[E] orthComplement H v₀) := inferInstance
    have : FiniteDimensional K₁ (orthComplement H₁ v₀₁) := inferInstance
    exact ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := fwd) hdim).mp hinj⟩)

/-- Pure-tensor action and Hermitian form compatibility of `inertOrthEquiv`. -/
theorem inertOrthEquiv_tmul_and_form {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    (hv₀₁ : (nonSplitSpace hσ H hcard1 Q).form
      (nonsplitVecEquiv (V := V) hσ hcard1 Q ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀))
      (nonsplitVecEquiv (V := V) hσ hcard1 Q ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀)) ≠ 0) :
    let j := inertOrthEquiv hσ H v₀ hv₀ hcard1 Q
    let H₁ := nonSplitSpace hσ H hcard1 Q
    let v₀₁ := nonsplitVecEquiv (V := V) hσ hcard1 Q ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀)
    (∀ (k₁ : Q.adicCompletion E) (u : orthComplement H v₀), (j (k₁ ⊗ₜ[E] u)).1 = k₁ ⊗ₜ[E] u.1) ∧
    (∀ y : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀,
      (j (nonsplitVecEquiv (V := orthComplement H v₀) hσ hcard1 Q y)).1 =
        nonsplitVecEquiv (V := V) hσ hcard1 Q (orthInclAdic H v₀ 𝔭 y)) ∧
    (∀ x₁ x₂ : Q.adicCompletion E ⊗[E] orthComplement H v₀,
      (orthComplementSpace H₁ v₀₁ hv₀₁).form (j x₁) (j x₂) =
        (nonSplitSpace hσ (orthComplementSpace H v₀ hv₀) hcard1 Q).form x₁ x₂) := by
  intro j H₁ v₀₁
  have htmul : ∀ (k₁ : Q.adicCompletion E) (u : orthComplement H v₀),
      (j (k₁ ⊗ₜ[E] u)).1 = k₁ ⊗ₜ[E] u.1 := fun k₁ u ↦ by
    change (inertOrthFwd hσ H v₀ hcard1 Q (k₁ ⊗ₜ[E] u)).1 = k₁ ⊗ₜ[E] u.1
    dsimp only [inertOrthFwd]
    rw [LinearMap.liftBaseChange_tmul, SetLike.val_smul]
    change k₁ • ((1 : Q.adicCompletion E) ⊗ₜ[E] u.1) = k₁ ⊗ₜ[E] u.1
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hincl : ∀ y : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀,
      (j (nonsplitVecEquiv (V := orthComplement H v₀) hσ hcard1 Q y)).1 =
        nonsplitVecEquiv (V := V) hσ hcard1 Q (orthInclAdic H v₀ 𝔭 y) := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ ih₁ ih₂ => rw [map_add, map_add, Submodule.coe_add, ih₁, ih₂, map_add, map_add]
    | tmul c₀ u =>
      have h1 := nonsplitVecEquiv_tmul (V := orthComplement H v₀) hσ hcard1 Q c₀ u
      have h2 := nonsplitVecEquiv_tmul (V := V) hσ hcard1 Q c₀ u.1
      rw [orthInclAdic_tmul, h1, h2, htmul]
  refine ⟨htmul, hincl, fun x₁ x₂ ↦ ?_⟩
  induction x₁ using TensorProduct.inductionOn with
  | add a₁ a₂ ih₁ ih₂ =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ih₁, ih₂]
  | tmul k₁ u₁ =>
    induction x₂ using TensorProduct.inductionOn with
    | add b₁ b₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | tmul k₂ u₂ =>
      rw [orthComplementSpace_form_apply, htmul, htmul, nonSplitSpace_form_tmul,
        nonSplitSpace_form_tmul, orthComplementSpace_form_apply]

/-- Completed orthogonal projection at an inert prime `Q` above `𝔭`. -/
@[expose]
def inertProjAt {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0) (t : 𝓞 F)
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :
    Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀) :=
  let R₀ := 𝔭.adicCompletionIntegers F
  let R₁ := Q.adicCompletionIntegers E
  let π₀ := (IsDiscreteValuationRing.exists_irreducible R₀).choose
  let eV := nonsplitVecEquiv (V := V) hσ hcard1 Q
  let H₁ := nonSplitSpace hσ H hcard1 Q
  let v₀₁ := eV ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀)
  have hv₀₁_ne : H₁.form v₀₁ v₀₁ ≠ 0 := by
    dsimp [v₀₁, eV]
    rw [nonsplitVecEquiv_tmul, map_one, nonSplitSpace_form_tmul, map_one, one_mul, one_mul]
    exact (map_ne_zero (algebraMap E (Q.adicCompletion E))).mpr hv₀
  let Λ₁ : Submodule R₁ (Q.adicCompletion E ⊗[E] V) := Submodule.span R₁ (eV '' Λ)
  let NW' := inertOrthProj H₁ v₀₁ hv₀₁_ne (algebraMap R₀ R₁ π₀) (tPrimeExp F t 𝔭) Λ₁
  let NW₁ := NW'.comap ((inertOrthEquiv hσ H v₀ hv₀ hcard1 Q).toLinearMap.restrictScalars R₁)
  ofNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q NW₁

/-- Local `U(orthComplement H v₀)`-equivariant orthogonal-projection lattice map at an inert
prime `𝔭`. -/
@[expose]
def localInertProj {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0) (t : 𝓞 F)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hinert : IsInertPrime F E 𝔭)
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :
    Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀) :=
  @inertProjAt F E V _ _ _ _ _ _ σ hσ _ _ _ _ _ H v₀ hv₀ t 𝔭
    (((isInertPrime_def F E 𝔭).mp hinert).2) (inertCanonQ (F := F) (E := E) 𝔭)
    (inertCanonQ_liesOver 𝔭) Λ

/-- Explicit unfolding of `localInertProj` at `Q = inertCanonQ 𝔭`. -/
theorem localInertProj_eq {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0) (t : 𝓞 F)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hinert : IsInertPrime F E 𝔭)
    (hv₀₁_ne :
      let hcard1 := ((isInertPrime_def F E 𝔭).mp hinert).2
      let Q := inertCanonQ (F := F) (E := E) 𝔭
      have _ : Q.asIdeal.LiesOver 𝔭.asIdeal := inertCanonQ_liesOver 𝔭
      (nonSplitSpace hσ H hcard1 Q).form
        (nonsplitVecEquiv (V := V) hσ hcard1 Q ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀))
        (nonsplitVecEquiv (V := V) hσ hcard1 Q ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀)) ≠ 0)
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :
    let hcard1 := ((isInertPrime_def F E 𝔭).mp hinert).2
    let Q := inertCanonQ (F := F) (E := E) 𝔭
    have _ : Q.asIdeal.LiesOver 𝔭.asIdeal := inertCanonQ_liesOver 𝔭
    let R₀ := 𝔭.adicCompletionIntegers F
    let R₁ := Q.adicCompletionIntegers E
    let π₀ := (IsDiscreteValuationRing.exists_irreducible R₀).choose
    let eV := nonsplitVecEquiv (V := V) hσ hcard1 Q
    let H₁ := nonSplitSpace hσ H hcard1 Q
    let v₀₁ := eV ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀)
    localInertProj hσ H v₀ hv₀ t hinert Λ =
      ofNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q
        ((inertOrthProj H₁ v₀₁ hv₀₁_ne (algebraMap R₀ R₁ π₀) (tPrimeExp F t 𝔭)
          (Submodule.span R₁ (eV '' Λ))).comap
          ((inertOrthEquiv hσ H v₀ hv₀ hcard1 Q).toLinearMap.restrictScalars R₁)) := by
  rfl

private theorem natCard_inert_residueField {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hinert : IsInertPrime F E 𝔭)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    Nat.card (IsLocalRing.ResidueField (Q.adicCompletionIntegers E)) =
      (Ideal.absNorm 𝔭.asIdeal) ^ 2 := by
  let _ : Field (𝓞 F ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
  have _ : Q.asIdeal.IsMaximal := Q.isMaximal
  have : Finite (𝓞 F ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
  have : Finite (𝓞 E ⧸ Q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
  have : FiniteDimensional (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ Q.asIdeal) := Module.Finite.of_finite
  change Nat.card (Q.adicCompletionIntegers E ⧸
    IsLocalRing.maximalIdeal (Q.adicCompletionIntegers E)) = _
  rw [← Nat.card_congr (Q.residueFieldEquivAdicCompletionIntegers (K := E)).toEquiv,
    Module.natCard_eq_pow_finrank (K := 𝓞 F ⧸ 𝔭.asIdeal) (V := 𝓞 E ⧸ Q.asIdeal),
    ← Ideal.inertiaDeg_eq_of_isMaximal 𝔭.asIdeal Q.asIdeal,
    (inert_ramification_and_inertiaDeg hinert Q.asIdeal).2, Ideal.absNorm_eq_natCard]

private theorem span_image_eq_toNonsplitSubmodule {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup U] [Module E U] [FiniteDimensional E U] [Module F U] [IsScalarTower F E U]
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] U)}
    (hOE : ∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] U), z ∈ Λ →
      (((LinearMap.lsmul E U (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) z ∈ Λ) :
    Submodule.span (Q.adicCompletionIntegers E)
      (nonsplitVecEquiv (V := U) hσ hcard1 Q '' (Λ : Set (𝔭.adicCompletion F ⊗[F] U))) =
      toNonsplitSubmodule (V := U) hσ hcard1 Q Λ hOE := by
  have hset : (nonsplitVecEquiv (V := U) hσ hcard1 Q '' (Λ : Set (𝔭.adicCompletion F ⊗[F] U))) =
      (toNonsplitSubmodule (V := U) hσ hcard1 Q Λ hOE : Set (Q.adicCompletion E ⊗[E] U)) := by
    ext x
    exact (mem_toNonsplitSubmodule_iff hσ hcard1 Q hOE).symm
  rw [hset, Submodule.span_eq]

private theorem inertDual_comap_equiv {K₀ K₁ R₁ Wₐ W_b : Type*} [Field K₀] [Field K₁]
    [Algebra K₀ K₁]
    [CommRing R₁] [IsLocalRing R₁] [Algebra R₁ K₁] {σQ : K₁ ≃ₐ[K₀] K₁}
    [AddCommGroup Wₐ] [Module K₁ Wₐ] [Module R₁ Wₐ] [IsScalarTower R₁ K₁ Wₐ]
    [AddCommGroup W_b] [Module K₁ W_b] [Module R₁ W_b] [IsScalarTower R₁ K₁ W_b]
    (HA : CMHermitianSpace K₀ K₁ σQ Wₐ) (HB : CMHermitianSpace K₀ K₁ σQ W_b)
    (j : Wₐ ≃ₗ[K₁] W_b) (hj_form : ∀ x y : Wₐ, HB.form (j x) (j y) = HA.form x y)
    (M' : Submodule R₁ W_b) :
    let jR : Wₐ →ₗ[R₁] W_b := j.toLinearMap.restrictScalars R₁
    let M₁ : Submodule R₁ Wₐ := M'.comap jR
    (IsFullLocal K₁ M₁ ↔ IsFullLocal K₁ M') ∧
    inertDual HA M₁ = (inertDual HB M').comap jR ∧
    (IsInertUnimodular HA M₁ ↔ IsInertUnimodular HB M') ∧
    (∀ π₁ : R₁, IsAlmostUnimodular HA π₁ M₁ ↔ IsAlmostUnimodular HB π₁ M') := by
  intro jR M₁
  let jEqvR : Wₐ ≃ₗ[R₁] W_b :=
    { j with
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul K₁ r, ← algebraMap_smul K₁ r]
        exact j.map_smul (algebraMap R₁ K₁ r) x }
  have hfull_iff : IsFullLocal K₁ M₁ ↔ IsFullLocal K₁ M' := by
    have hsp : Submodule.span K₁ (M₁ : Set Wₐ) = ⊤ ↔ Submodule.span K₁ (M' : Set W_b) = ⊤ := by
      refine ⟨fun htop ↦ ?_, fun htop ↦ ?_⟩
      · rw [Submodule.eq_top_iff']
        intro y
        have hx : j.symm y ∈ Submodule.span K₁ (M₁ : Set Wₐ) := htop ▸ Submodule.mem_top
        have hmap : ∀ x ∈ Submodule.span K₁ (M₁ : Set Wₐ),
            j x ∈ Submodule.span K₁ (M' : Set W_b) := fun x hx₀ ↦ by
          induction hx₀ using Submodule.span_induction with
          | mem u hu => exact Submodule.subset_span hu
          | zero =>
            rw [map_zero]
            exact Submodule.zero_mem _
          | add _ _ _ _ h₁ h₂ =>
            rw [map_add]
            exact Submodule.add_mem _ h₁ h₂
          | smul c _ _ ih =>
            rw [j.map_smul]
            exact Submodule.smul_mem _ c ih
        simpa only [j.apply_symm_apply] using hmap (j.symm y) hx
      · rw [Submodule.eq_top_iff']
        intro x
        have hy : j x ∈ Submodule.span K₁ (M' : Set W_b) := htop ▸ Submodule.mem_top
        have hmap : ∀ y ∈ Submodule.span K₁ (M' : Set W_b),
            j.symm y ∈ Submodule.span K₁ (M₁ : Set Wₐ) := fun y hy₀ ↦ by
          induction hy₀ using Submodule.span_induction with
          | mem v hv =>
            exact Submodule.subset_span (by
              change j (j.symm v) ∈ M'
              rw [j.apply_symm_apply]
              exact hv)
          | zero =>
            rw [map_zero]
            exact Submodule.zero_mem _
          | add _ _ _ _ h₁ h₂ =>
            rw [map_add]
            exact Submodule.add_mem _ h₁ h₂
          | smul c _ _ ih =>
            rw [j.symm.map_smul]
            exact Submodule.smul_mem _ c ih
        simpa only [j.symm_apply_apply] using hmap (j x) hy
    let subEqv : ↥M₁ ≃ₗ[R₁] ↥M' :=
      { toFun := fun x ↦ ⟨j x.1, x.2⟩
        invFun := fun y ↦ ⟨j.symm y.1, by
          rw [Submodule.mem_comap]
          change j (j.symm y.1) ∈ M'
          rw [j.apply_symm_apply]
          exact y.2⟩
        left_inv := fun x ↦ Subtype.ext (j.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (j.apply_symm_apply y.1)
        map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add j x₁.1 x₂.1)
        map_smul' := fun r x ↦ Subtype.ext (jEqvR.map_smul r x.1) }
    exact ⟨fun ⟨hs, hf⟩ ↦ ⟨hsp.mp hs, @Module.Finite.equiv R₁ ↥M₁ ↥M' _ _ _ _ _ hf subEqv⟩,
      fun ⟨hs, hf⟩ ↦ ⟨hsp.mpr hs, @Module.Finite.equiv R₁ ↥M' ↥M₁ _ _ _ _ _ hf subEqv.symm⟩⟩
  have hdual : inertDual HA M₁ = (inertDual HB M').comap jR := by
    ext x
    change (∀ y ∈ M₁, HA.form x y ∈ Set.range (algebraMap R₁ K₁)) ↔
      ∀ y' ∈ M', HB.form (j x) y' ∈ Set.range (algebraMap R₁ K₁)
    refine ⟨fun hx y' hy' ↦ ?_, fun hx y hy ↦ ?_⟩
    · have hmem : j.symm y' ∈ M₁ := by
        rw [Submodule.mem_comap]
        change j (j.symm y') ∈ M'
        rwa [j.apply_symm_apply]
      simpa only [← hj_form x (j.symm y'), j.apply_symm_apply] using hx (j.symm y') hmem
    · rw [← hj_form x y]
      exact hx (j y) hy
  have hcomap_inj : ∀ {A B : Submodule R₁ W_b},
      Submodule.comap jR A ≤ Submodule.comap jR B ↔ A ≤ B := by
    intro A B
    refine ⟨fun h y hy ↦ ?_, fun h _ hx ↦ h hx⟩
    have hm : j.symm y ∈ Submodule.comap jR A := by
      rw [Submodule.mem_comap]
      change j (j.symm y) ∈ A
      rwa [j.apply_symm_apply]
    have hb : j (j.symm y) ∈ B := h hm
    rwa [j.apply_symm_apply] at hb
  have hsd_iff : IsInertUnimodular HA M₁ ↔ IsInertUnimodular HB M' := by
    refine ⟨fun ⟨hf, hd⟩ ↦ ⟨hfull_iff.mp hf, le_antisymm ?_ ?_⟩,
      fun ⟨hf, hd⟩ ↦ ⟨hfull_iff.mpr hf, by rw [hdual, hd]⟩⟩
    · exact hcomap_inj.mp (by rw [← hdual, hd])
    · exact hcomap_inj.mp (by rw [← hdual, hd])
  refine ⟨hfull_iff, hdual, hsd_iff, fun π₁ ↦ ?_⟩
  have hsmul_comap : π₁ • (inertDual HB M').comap jR = (π₁ • inertDual HB M').comap jR := by
    ext x
    rw [Submodule.mem_comap, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun ⟨d, hd, hdx⟩ ↦ ⟨j d, hd, by rw [← hdx]
                                            exact (jEqvR.map_smul π₁ d).symm⟩,
      fun ⟨d', hd', hd'x⟩ ↦ ⟨j.symm d',
        by rw [Submodule.mem_comap]
           change j (j.symm d') ∈ inertDual HB M'
           rwa [j.apply_symm_apply],
        j.injective (by
          rw [← algebraMap_smul K₁ π₁, j.map_smul, j.apply_symm_apply,
            algebraMap_smul K₁ π₁, hd'x]
          rfl)⟩⟩
  let D₁ := inertDual HA M₁
  let D' := inertDual HB M'
  let eD : ↥D₁ ≃+ ↥D' :=
    { toFun := fun x ↦ ⟨j x.1, by have hx : x.1 ∈ inertDual HA M₁ := x.2
                                  rwa [hdual] at hx⟩
      invFun := fun y ↦ ⟨j.symm y.1, by
        change j.symm y.1 ∈ inertDual HA M₁
        rw [hdual, Submodule.mem_comap]
        change j (j.symm y.1) ∈ D'
        rw [j.apply_symm_apply]
        exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (j.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (j.apply_symm_apply y.1)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add j x₁.1 x₂.1) }
  let qEqv : (↥D₁ ⧸ M₁.comap D₁.subtype) ≃ (↥D' ⧸ M'.comap D'.subtype) :=
    Quotient.congr eD.toEquiv fun x₁ x₂ ↦ by
      rw [Submodule.quotientRel_def, Submodule.quotientRel_def]
      change x₁.1 - x₂.1 ∈ M₁ ↔ j x₁.1 - j x₂.1 ∈ M'
      rw [← map_sub j]
      rfl
  refine ⟨fun ⟨hf, hle, hsm, hc⟩ ↦ ⟨hfull_iff.mp hf,
      hcomap_inj.mp (by rwa [← hdual]),
      hcomap_inj.mp (by rwa [← hsmul_comap, ← hdual]),
      (Nat.card_congr qEqv).symm.trans hc⟩,
    fun ⟨hf, hle, hsm, hc⟩ ↦ ⟨hfull_iff.mpr hf,
      by rw [hdual]
         exact hcomap_inj.mpr hle,
      by rw [hdual, hsmul_comap]
         exact hcomap_inj.mpr hsm,
      (Nat.card_congr qEqv).trans hc⟩⟩

/-- `U(orthComplement H v₀)(F_𝔭)`-equivariance of `localInertProj`. -/
theorem localInertProj_equivariant {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0) (t : 𝓞 F)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hinert : IsInertPrime F E 𝔭)
    (ψ : localAdicUnitary (orthComplementSpace H v₀ hv₀) 𝔭)
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :
    localInertProj hσ H v₀ hv₀ t hinert
      (Λ.map ((extendAdicUnitary hσ H v₀ hv₀ 𝔭 ψ).1.toLinearMap.restrictScalars
        (𝔭.adicCompletionIntegers F))) =
      (localInertProj hσ H v₀ hv₀ t hinert Λ).map
        (ψ.1.toLinearMap.restrictScalars (𝔭.adicCompletionIntegers F)) := by
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  let Q := inertCanonQ (F := F) (E := E) 𝔭
  have : Q.asIdeal.LiesOver 𝔭.asIdeal := inertCanonQ_liesOver 𝔭
  have hcard1 := ((isInertPrime_def F E 𝔭).mp hinert).2
  let K₁ := Q.adicCompletion E
  let R₁ := Q.adicCompletionIntegers E
  let eV := nonsplitVecEquiv (V := V) hσ hcard1 Q
  let eW := nonsplitVecEquiv (V := orthComplement H v₀) hσ hcard1 Q
  let H₁ := nonSplitSpace hσ H hcard1 Q
  let v₀₁ := eV ((1 : K₀) ⊗ₜ[F] v₀)
  have hv₀₁_ne : H₁.form v₀₁ v₀₁ ≠ 0 := by
    dsimp [v₀₁, eV]
    rw [nonsplitVecEquiv_tmul, map_one, nonSplitSpace_form_tmul, map_one, one_mul, one_mul]
    exact (map_ne_zero (algebraMap E K₁)).mpr hv₀
  let j := inertOrthEquiv hσ H v₀ hv₀ hcard1 Q
  obtain ⟨_, hji, hjf⟩ := inertOrthEquiv_tmul_and_form hσ H v₀ hv₀ hcard1 Q hv₀₁_ne
  obtain ⟨ψ₁, hψ₁_def, hψ₁_form⟩ :=
    (nonSplit_unitary_iff hσ (orthComplementSpace H v₀ hv₀) hcard1 Q).1 ψ
  have hψ₁_eq : ∀ y : K₀ ⊗[F] orthComplement H v₀, ψ₁ (eW y) = eW (ψ.1 y) := fun y ↦ by
    rw [hψ₁_def, eW.symm_apply_apply]
  let ψ₁' : orthComplement H₁ v₀₁ ≃ₗ[K₁] orthComplement H₁ v₀₁ := j.symm.trans (ψ₁.trans j)
  have hψ₁'_form : ∀ u₁ u₂ : orthComplement H₁ v₀₁,
      (orthComplementSpace H₁ v₀₁ hv₀₁_ne).form (ψ₁' u₁) (ψ₁' u₂) =
        (orthComplementSpace H₁ v₀₁ hv₀₁_ne).form u₁ u₂ := fun u₁ u₂ ↦ by
    change (orthComplementSpace H₁ v₀₁ hv₀₁_ne).form (j (ψ₁ (j.symm u₁))) (j (ψ₁ (j.symm u₂))) = _
    rw [hjf, hψ₁_form, ← hjf, j.apply_symm_apply, j.apply_symm_apply]
  let g := extendAdicUnitary hσ H v₀ hv₀ 𝔭 ψ
  let g₁' := extendOrthIsometry H₁ v₀₁ hv₀₁_ne ψ₁'
  have hg_inter : ∀ z : K₀ ⊗[F] V, eV (g.1 z) = g₁' (eV z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
    | tmul c₀ x =>
      let a : E := H.form x v₀ / H.form v₀ v₀
      let u : orthComplement H v₀ := ⟨x - a • v₀, by
        rw [mem_orthComplement_iff, map_sub, LinearMap.sub_apply, H.form_smul_left]
        dsimp only [a]
        rw [div_mul_cancel₀ _ hv₀, sub_self]⟩
      have hx_eq : c₀ ⊗ₜ[F] x =
          c₀ • (((LinearMap.lsmul E V a).restrictScalars F).baseChange K₀ ((1 : K₀) ⊗ₜ[F] v₀)) +
            orthInclAdic H v₀ 𝔭 (c₀ ⊗ₜ[F] u) := by
        rw [orthInclAdic_tmul, LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars,
          LinearMap.lsmul_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
          ← TensorProduct.tmul_add]
        congr 1
        dsimp only [u]
        abel
      rw [hx_eq, map_add g.1, map_add eV, map_add eV, map_add g₁']
      congr 1
      · rw [g.1.map_smul, eV.map_smul, eV.map_smul, ← IsScalarTower.algebraMap_smul K₁ c₀,
          ← IsScalarTower.algebraMap_smul K₁ c₀, g₁'.map_smul]
        have hg_av₀ : g.1 ((((LinearMap.lsmul E V a).restrictScalars F).baseChange K₀)
            ((1 : K₀) ⊗ₜ[F] v₀)) =
            (((LinearMap.lsmul E V a).restrictScalars F).baseChange K₀)
              ((1 : K₀) ⊗ₜ[F] v₀) := by
          rw [LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars, LinearMap.lsmul_apply]
          exact extendAdicUnitary_vec hσ H v₀ hv₀ 𝔭 ψ a
        have he_av₀ : eV ((((LinearMap.lsmul E V a).restrictScalars F).baseChange K₀)
            ((1 : K₀) ⊗ₜ[F] v₀)) = algebraMap E K₁ a • v₀₁ := by
          rw [LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars, LinearMap.lsmul_apply,
            nonsplitVecEquiv_tmul, map_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
          dsimp only [v₀₁, eV]
          rw [nonsplitVecEquiv_tmul, map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hg_av₀, he_av₀, g₁'.map_smul, extendOrthIsometry_vec,
          IsScalarTower.algebraMap_smul K₁ c₀]
      · rw [extendAdicUnitary_orthIncl, ← hji, ← hji, ← hψ₁_eq,
          extendOrthIsometry_coe]
        change (j (ψ₁ (eW (c₀ ⊗ₜ[F] u)))).1 = (j (ψ₁ (j.symm (j (eW (c₀ ⊗ₜ[F] u)))))).1
        rw [j.symm_apply_apply]
  rw [localInertProj_eq hσ H v₀ hv₀ t hinert hv₀₁_ne,
    localInertProj_eq hσ H v₀ hv₀ t hinert hv₀₁_ne]
  have himg_eq : (eV '' ((Λ.map (g.1.toLinearMap.restrictScalars R₀) :
      Submodule R₀ (K₀ ⊗[F] V)) : Set (K₀ ⊗[F] V))) =
      g₁' '' (eV '' (Λ : Set (K₀ ⊗[F] V))) := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨eV z, ⟨z, hz, rfl⟩, (hg_inter z).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨g.1 z, ⟨z, hz, rfl⟩, hg_inter z⟩
  have hspan_map : Submodule.span R₁ (g₁' '' (eV '' (Λ : Set (K₀ ⊗[F] V)))) =
      (Submodule.span R₁ (eV '' (Λ : Set (K₀ ⊗[F] V)))).map
        (g₁'.toLinearMap.restrictScalars R₁) := by
    have hgR : (g₁' : (K₁ ⊗[E] V) → (K₁ ⊗[E] V)) = (g₁'.toLinearMap.restrictScalars R₁) := rfl
    rw [hgR, ← Submodule.map_span]
  rw [himg_eq, hspan_map, inertOrthProj_equivariant H₁ v₀₁ hv₀₁_ne _ _ _ ψ₁' hψ₁'_form]
  ext y
  rw [mem_ofNonsplitSubmodule_iff, Submodule.mem_map]
  simp only [Submodule.mem_comap, Submodule.mem_map, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨u, hu, heq⟩
    refine ⟨ψ.1.symm y, ?_, ψ.1.apply_symm_apply y⟩
    rw [mem_ofNonsplitSubmodule_iff, Submodule.mem_comap]
    change j (eW (ψ.1.symm y)) ∈ _
    have hu_eq : j (eW (ψ.1.symm y)) = u := by
      have h1 : ψ₁' (j (eW (ψ.1.symm y))) = j (eW y) := by
        change j (ψ₁ (j.symm (j (eW (ψ.1.symm y))))) = j (eW y)
        rw [j.symm_apply_apply, hψ₁_eq, ψ.1.apply_symm_apply]
      exact ψ₁'.injective (h1.trans heq.symm)
    rwa [hu_eq]
  · rintro ⟨y₀, hy₀, rfl⟩
    rw [mem_ofNonsplitSubmodule_iff, Submodule.mem_comap] at hy₀
    refine ⟨j (eW y₀), hy₀, ?_⟩
    change j (ψ₁ (j.symm (j (eW y₀)))) = j (eW (ψ.1 y₀))
    rw [j.symm_apply_apply, hψ₁_eq]

private theorem inert_vec_unit_form {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {t : 𝓞 F} (ht_ne : t ≠ 0) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hinert : IsInertPrime F E 𝔭) :
    let R₀ := 𝔭.adicCompletionIntegers F
    let Q := inertCanonQ (F := F) (E := E) 𝔭
    have : Q.asIdeal.LiesOver 𝔭.asIdeal := inertCanonQ_liesOver 𝔭
    let hcard1 := ((isInertPrime_def F E 𝔭).mp hinert).2
    let R₁ := Q.adicCompletionIntegers E
    let π₀ := (IsDiscreteValuationRing.exists_irreducible R₀).choose
    let H₁ := nonSplitSpace hσ H hcard1 Q
    let v₀₁ := nonsplitVecEquiv (V := V) hσ hcard1 Q ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀)
    Irreducible π₀ ∧ Finite (IsLocalRing.ResidueField R₁) ∧ H₁.form v₀₁ v₀₁ ≠ 0 ∧
      ∃ u_t : R₀, IsUnit u_t ∧ H₁.form v₀₁ v₀₁ =
        algebraMap R₁ (Q.adicCompletion E)
          ((algebraMap R₀ R₁ π₀) ^ (tPrimeExp F t 𝔭) * algebraMap R₀ R₁ u_t) := by
  intro R₀ Q _ hcard1 R₁ π₀ H₁ v₀₁
  let K₀ := 𝔭.adicCompletion F
  let K₁ := Q.adicCompletion E
  have hπ₀ : Irreducible π₀ := (IsDiscreteValuationRing.exists_irreducible R₀).choose_spec
  have hfin_res : Finite (IsLocalRing.ResidueField R₁) :=
    have : Finite (𝓞 E ⧸ Q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
    Finite.of_equiv _ (Q.residueFieldEquivAdicCompletionIntegers (K := E)).toEquiv
  obtain ⟨hσQ_ne, _, _, _⟩ := nonsplitLocalAut_props hσ hcard1 Q
  have hv₀₁_ne : H₁.form v₀₁ v₀₁ ≠ 0 := by
    dsimp [v₀₁]
    rw [nonsplitVecEquiv_tmul, map_one, nonSplitSpace_form_tmul, map_one, one_mul, one_mul]
    exact (map_ne_zero (algebraMap E K₁)).mpr hv₀
  obtain ⟨u_t, hu_t, ht_eq⟩ := algebraMap_eq_uniformizer_pow_mul_unit ht_ne 𝔭 hπ₀
  refine ⟨hπ₀, hfin_res, hv₀₁_ne, u_t, hu_t, ?_⟩
  rw [← H₁.algebraMap_quadFForm hσQ_ne, (nonSplitSpace_symm_and_quad hσ H hcard1 Q).2,
    QuadraticForm.baseChange_tmul, hv₀_quad, one_mul, Algebra.smul_def, mul_one,
    𝔭.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers t, ht_eq, ← map_pow,
    ← map_mul]
  let r₀ : R₀ := π₀ ^ tPrimeExp F t 𝔭 * u_t
  change algebraMap K₀ K₁ (r₀ : K₀) = ((algebraMap R₀ R₁ r₀ : R₁) : K₁)
  rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
    HeightOneSpectrum.coe_adicCompletionIntegersExtension,
    HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]

/-- Dual and fullness properties of `localInertProj` at an unramified inert prime `𝔭`. -/
theorem localInertProj_properties {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {t : 𝓞 F} (ht_ne : t ≠ 0) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hinert : IsInertPrime F E 𝔭)
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)}
    (hOE : ∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] V), z ∈ Λ →
      (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) z ∈ Λ)
    (hspan : Submodule.span (𝔭.adicCompletion F) (Λ : Set (𝔭.adicCompletion F ⊗[F] V)) = ⊤)
    (hfin : Module.Finite (𝔭.adicCompletionIntegers F) Λ)
    (hsd : localHermitianDual H 𝔭 Λ = Λ)
    (hv₀_mem : (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀ ∈ Λ) :
    let NW := localInertProj hσ H v₀ hv₀ t hinert Λ
    let HW := orthComplementSpace H v₀ hv₀
    (∀ (r : 𝓞 E) (y : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀), y ∈ NW →
      (((LinearMap.lsmul E (orthComplement H v₀) (algebraMap (𝓞 E) E r)).restrictScalars
        F).baseChange (𝔭.adicCompletion F)) y ∈ NW) ∧
    Submodule.span (𝔭.adicCompletion F) (NW : Set (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)) =
      ⊤ ∧
    Module.Finite (𝔭.adicCompletionIntegers F) NW ∧
    (Even (tPrimeExp F t 𝔭) → localHermitianDual HW 𝔭 NW = NW) ∧
    (Odd (tPrimeExp F t 𝔭) →
      NW ≤ localHermitianDual HW 𝔭 NW ∧
      Ideal.map (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F)) 𝔭.asIdeal •
        localHermitianDual HW 𝔭 NW ≤ NW ∧
      Nat.card (↥(localHermitianDual HW 𝔭 NW) ⧸ NW.comap (localHermitianDual HW 𝔭 NW).subtype) =
        (Ideal.absNorm 𝔭.asIdeal) ^ 2) := by
  intro NW HW
  obtain ⟨hπ₀, hfin_res, hv₀₁_ne, u_t, hu_t, hv₀₁_form⟩ :=
    inert_vec_unit_form hσ H hv₀ ht_ne hv₀_quad hinert
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  let Q := inertCanonQ (F := F) (E := E) 𝔭
  have : Q.asIdeal.LiesOver 𝔭.asIdeal := inertCanonQ_liesOver 𝔭
  have : Finite (IsLocalRing.ResidueField (Q.adicCompletionIntegers E)) := hfin_res
  have hcard1 := ((isInertPrime_def F E 𝔭).mp hinert).2
  let K₁ := Q.adicCompletion E
  let R₁ := Q.adicCompletionIntegers E
  let π₀ := (IsDiscreteValuationRing.exists_irreducible R₀).choose
  obtain ⟨_, hπ₁_irr, _, _, _⟩ := inert_local_ring_props hσ hinert Q hπ₀
  obtain ⟨_, hσ_compat, _, _⟩ := nonsplitInvolution_props hσ hcard1 Q
  let eW := nonsplitVecEquiv (V := orthComplement H v₀) hσ hcard1 Q
  let H₁ := nonSplitSpace hσ H hcard1 Q
  let v₀₁ := nonsplitVecEquiv (V := V) hσ hcard1 Q ((1 : K₀) ⊗ₜ[F] v₀)
  let Λ₁ := toNonsplitSubmodule (V := V) hσ hcard1 Q Λ hOE
  have hΛ₁_sd : IsInertUnimodular H₁ Λ₁ := by
    refine ⟨(full_local_iff_isFullLocal hσ hcard1 Q hOE).mp ⟨hspan, hfin⟩, ?_⟩
    rw [← inert_unramified_dual_eq hσ H hinert Q hOE]
    ext x
    simp only [Λ₁, mem_toNonsplitSubmodule_iff, Set.mem_image, hsd]
  have hv₀₁_mem : v₀₁ ∈ Λ₁ :=
    (mem_toNonsplitSubmodule_iff hσ hcard1 Q hOE).mpr ⟨_, hv₀_mem, rfl⟩
  let j := inertOrthEquiv hσ H v₀ hv₀ hcard1 Q
  obtain ⟨_, _, hjf⟩ := inertOrthEquiv_tmul_and_form hσ H v₀ hv₀ hcard1 Q hv₀₁_ne
  let NW' := inertOrthProj H₁ v₀₁ hv₀₁_ne (algebraMap R₀ R₁ π₀) (tPrimeExp F t 𝔭) Λ₁
  let NW₁ := NW'.comap (j.toLinearMap.restrictScalars R₁)
  have hNW_eq : NW = ofNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q NW₁ := by
    dsimp only [NW]
    rw [localInertProj_eq hσ H v₀ hv₀ t hinert hv₀₁_ne,
      span_image_eq_toNonsplitSubmodule hσ hcard1 Q hOE]
  obtain ⟨hOE_of, hto_of, hof_to⟩ :=
    ofNonsplitSubmodule_oe_stable_and_inv (U := orthComplement H v₀) hσ hcard1 Q
  have hNW_OE : ∀ (r : 𝓞 E) (y : K₀ ⊗[F] orthComplement H v₀), y ∈ NW →
      (((LinearMap.lsmul E (orthComplement H v₀) (algebraMap (𝓞 E) E r)).restrictScalars
        F).baseChange K₀) y ∈ NW := by
    rw [hNW_eq]
    exact hOE_of NW₁
  have hto_NW : toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q NW hNW_OE = NW₁ := by
    rw [← hto_of NW₁ (hOE_of NW₁)]
    ext x
    rw [mem_toNonsplitSubmodule_iff, mem_toNonsplitSubmodule_iff]
    exact ⟨fun ⟨y, hy, heq⟩ ↦ ⟨y, hNW_eq ▸ hy, heq⟩,
      fun ⟨y, hy, heq⟩ ↦ ⟨y, hNW_eq.symm ▸ hy, heq⟩⟩
  obtain ⟨_, _, hsd_j, halm_j⟩ := inertDual_comap_equiv
    (nonSplitSpace hσ HW hcard1 Q) (orthComplementSpace H₁ v₀₁ hv₀₁_ne) j hjf NW'
  have hNW₁_full : IsFullLocal K₁ NW₁ := by
    rcases Nat.even_or_odd (tPrimeExp F t 𝔭) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm2 : tPrimeExp F t 𝔭 = 2 * m := by omega
      exact (hsd_j.mpr (by
        dsimp only [NW']
        rw [hm2]
        exact isInertSelfDual_inertOrthProj_even hσ_compat hπ₁_irr hu_t H₁ hv₀₁_ne m
          (hm2 ▸ hv₀₁_form) hΛ₁_sd hv₀₁_mem)).1
    · exact ((halm_j _).mpr (by
        dsimp only [NW']
        rw [hm]
        exact isInertAlmostSelfDual_inertOrthProj_odd hσ_compat hπ₁_irr hu_t H₁ hv₀₁_ne m
          (hm ▸ hv₀₁_form) hΛ₁_sd hv₀₁_mem)).1
  obtain ⟨hNW_span, hNW_fin⟩ :=
    (full_local_iff_isFullLocal hσ hcard1 Q hNW_OE).mpr
      (by rw [hto_NW]
          exact hNW₁_full)
  refine ⟨hNW_OE, hNW_span, hNW_fin, fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have hm2 : tPrimeExp F t 𝔭 = 2 * m := by omega
    have hsd₁ : inertDual (nonSplitSpace hσ HW hcard1 Q) NW₁ = NW₁ := (hsd_j.mpr (by
      dsimp only [NW']
      rw [hm2]
      exact isInertSelfDual_inertOrthProj_even hσ_compat hπ₁_irr hu_t H₁ hv₀₁_ne m
        (hm2 ▸ hv₀₁_form) hΛ₁_sd hv₀₁_mem)).2
    have hdual_ns : toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q
        (localHermitianDual HW 𝔭 NW)
        (fun r _ hz ↦ localHermitianDual_oe_stable hσ HW 𝔭 hNW_OE r hz) =
        inertDual (nonSplitSpace hσ HW hcard1 Q)
          (toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q NW hNW_OE) :=
      inert_unramified_dual_eq hσ HW hinert Q hNW_OE
    have hdual_ns' : toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q
        (localHermitianDual HW 𝔭 NW)
        (fun r _ hz ↦ localHermitianDual_oe_stable hσ HW 𝔭 hNW_OE r hz) =
        toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q NW hNW_OE := by
      calc _ = inertDual (nonSplitSpace hσ HW hcard1 Q) NW₁ := by rw [hdual_ns, hto_NW]
        _ = NW₁ := hsd₁
        _ = _ := hto_NW.symm
    have hap := congrArg (ofNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q) hdual_ns'
    rwa [hof_to _ (fun r _ hz ↦ localHermitianDual_oe_stable hσ HW 𝔭 hNW_OE r hz),
      hof_to _ hNW_OE] at hap
  · obtain ⟨_, hle₁, hsm₁, hcard₁⟩ := (halm_j _).mpr (by
      dsimp only [NW']
      rw [hm]
      exact isInertAlmostSelfDual_inertOrthProj_odd hσ_compat hπ₁_irr hu_t H₁ hv₀₁_ne m
        (hm ▸ hv₀₁_form) hΛ₁_sd hv₀₁_mem)
    let D_loc := localHermitianDual HW 𝔭 NW
    have hD_OE : ∀ (r : 𝓞 E) (y : K₀ ⊗[F] orthComplement H v₀), y ∈ D_loc →
        (((LinearMap.lsmul E (orthComplement H v₀) (algebraMap (𝓞 E) E r)).restrictScalars
          F).baseChange K₀) y ∈ D_loc :=
      fun r _ hz ↦ localHermitianDual_oe_stable hσ HW 𝔭 hNW_OE r hz
    have hD_to : toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q D_loc hD_OE =
        inertDual (nonSplitSpace hσ HW hcard1 Q) NW₁ := by
      have hd0 : toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q D_loc hD_OE =
          inertDual (nonSplitSpace hσ HW hcard1 Q)
            (toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q NW hNW_OE) :=
        inert_unramified_dual_eq hσ HW hinert Q hNW_OE
      rwa [hto_NW] at hd0
    refine ⟨fun y hy ↦ ?_, Submodule.smul_le.mpr fun r hr d hd ↦ ?_, ?_⟩
    · have hmem_NW₁ : eW y ∈ NW₁ := by
        rw [← hto_NW]
        exact (mem_toNonsplitSubmodule_iff hσ hcard1 Q hNW_OE).mpr ⟨y, hy, rfl⟩
      have hy₁ : eW y ∈ inertDual (nonSplitSpace hσ HW hcard1 Q) NW₁ := hle₁ hmem_NW₁
      have hy₁' : eW y ∈ toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q D_loc hD_OE :=
        by rwa [hD_to]
      obtain ⟨y', hy', heq⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q hD_OE).mp hy₁'
      exact eW.injective heq ▸ hy'
    · rw [𝔭.map_asIdeal_adicCompletionIntegers, hπ₀.maximalIdeal_eq] at hr
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
      rw [mul_comm, mul_smul]
      refine NW.smul_mem c ?_
      have hd₁ : eW d ∈ inertDual (nonSplitSpace hσ HW hcard1 Q) NW₁ := by
        rw [← hD_to]
        exact (mem_toNonsplitSubmodule_iff hσ hcard1 Q hD_OE).mpr ⟨d, hd, rfl⟩
      have hπd₁ : (algebraMap R₀ R₁ π₀) • eW d ∈ NW₁ :=
        hsm₁ ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨eW d, hd₁, rfl⟩)
      rw [hNW_eq, mem_ofNonsplitSubmodule_iff]
      have heq_sm : eW (π₀ • d) = (algebraMap R₀ R₁ π₀) • eW d := by
        change eW ((π₀ : K₀) • d) = ((algebraMap R₀ R₁ π₀ : R₁) : K₁) • eW d
        rw [eW.map_smul, ← IsScalarTower.algebraMap_smul K₁ (π₀ : K₀),
          HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
          HeightOneSpectrum.coe_adicCompletionIntegersExtension,
          HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
      rwa [heq_sm]
    · have hcard_res : Nat.card (IsLocalRing.ResidueField R₁) =
          (Ideal.absNorm 𝔭.asIdeal) ^ 2 := natCard_inert_residueField hinert Q
      let D₁ := inertDual (nonSplitSpace hσ HW hcard1 Q) NW₁
      let eD : ↥D_loc ≃+ ↥D₁ :=
        { toFun := fun z ↦ ⟨eW z.1, by
            change eW z.1 ∈ inertDual (nonSplitSpace hσ HW hcard1 Q) NW₁
            rw [← hD_to]
            exact (mem_toNonsplitSubmodule_iff hσ hcard1 Q hD_OE).mpr ⟨z.1, z.2, rfl⟩⟩
          invFun := fun x ↦ ⟨eW.symm x.1, by
            have hx' : x.1 ∈
                toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q D_loc hD_OE := by
              rw [hD_to]
              exact x.2
            obtain ⟨z', hz', heq⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q hD_OE).mp hx'
            exact eW.injective (heq.trans (eW.apply_symm_apply x.1).symm) ▸ hz'⟩
          left_inv := fun z ↦ Subtype.ext (eW.symm_apply_apply z.1)
          right_inv := fun x ↦ Subtype.ext (eW.apply_symm_apply x.1)
          map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add eW z₁.1 z₂.1) }
      let qEqv : (↥D_loc ⧸ NW.comap D_loc.subtype) ≃ (↥D₁ ⧸ NW₁.comap D₁.subtype) :=
        Quotient.congr eD.toEquiv fun z₁ z₂ ↦ by
          rw [Submodule.quotientRel_def, Submodule.quotientRel_def]
          change z₁.1 - z₂.1 ∈ NW ↔ eW z₁.1 - eW z₂.1 ∈ NW₁
          rw [← map_sub eW, hNW_eq, mem_ofNonsplitSubmodule_iff]
      exact (Nat.card_congr qEqv).trans (hcard₁.trans hcard_res)

/-- Local fiber of `𝓞 E`-stable self-dual full `R_𝔭`-lattices containing `1 ⊗ₜ v₀` with
`localInertProj ... Λ = NW`. -/
@[expose]
def InertLocalFiber {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0) (t : 𝓞 F)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hinert : IsInertPrime F E 𝔭)
    (NW : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)) :
    Set (Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :=
  {Λ | (∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] V), z ∈ Λ →
        (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
          (𝔭.adicCompletion F)) z ∈ Λ) ∧
      IsFullAdic 𝔭 Λ ∧
      localHermitianDual H 𝔭 Λ = Λ ∧
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀ ∈ Λ ∧
      localInertProj hσ H v₀ hv₀ t hinert Λ = NW}

/-- Membership in `InertLocalFiber`. -/
theorem mem_inertLocalFiber_iff {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0) (t : 𝓞 F)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hinert : IsInertPrime F E 𝔭)
    (NW : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀))
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] V)) :
    Λ ∈ InertLocalFiber hσ H v₀ hv₀ t hinert NW ↔
      (∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] V), z ∈ Λ →
        (((LinearMap.lsmul E V (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
          (𝔭.adicCompletion F)) z ∈ Λ) ∧
      IsFullAdic 𝔭 Λ ∧
      localHermitianDual H 𝔭 Λ = Λ ∧
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀ ∈ Λ ∧
      localInertProj hσ H v₀ hv₀ t hinert Λ = NW := Iff.rfl

private def inertLocalFiberEquiv {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0) (t : 𝓞 F)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hinert : IsInertPrime F E 𝔭)
    (hv₀₁_ne :
      let hcard1 := ((isInertPrime_def F E 𝔭).mp hinert).2
      let Q := inertCanonQ (F := F) (E := E) 𝔭
      have _ : Q.asIdeal.LiesOver 𝔭.asIdeal := inertCanonQ_liesOver 𝔭
      (nonSplitSpace hσ H hcard1 Q).form
        (nonsplitVecEquiv (V := V) hσ hcard1 Q ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀))
        (nonsplitVecEquiv (V := V) hσ hcard1 Q ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀)) ≠ 0)
    {NW : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)}
    (hNW_OE : ∀ (r : 𝓞 E) (y : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀), y ∈ NW →
      (((LinearMap.lsmul E (orthComplement H v₀) (algebraMap (𝓞 E) E r)).restrictScalars
        F).baseChange (𝔭.adicCompletion F)) y ∈ NW) :
    let hcard1 := ((isInertPrime_def F E 𝔭).mp hinert).2
    let Q := inertCanonQ (F := F) (E := E) 𝔭
    have _ : Q.asIdeal.LiesOver 𝔭.asIdeal := inertCanonQ_liesOver 𝔭
    let R₀ := 𝔭.adicCompletionIntegers F
    let R₁ := Q.adicCompletionIntegers E
    let π₀ := (IsDiscreteValuationRing.exists_irreducible R₀).choose
    let H₁ := nonSplitSpace hσ H hcard1 Q
    let v₀₁ := nonsplitVecEquiv (V := V) hσ hcard1 Q ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀)
    let j := inertOrthEquiv hσ H v₀ hv₀ hcard1 Q
    let NW' := (toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q NW hNW_OE).map
      (j.toLinearMap.restrictScalars R₁)
    InertLocalFiber hσ H v₀ hv₀ t hinert NW ≃
      inertDVRFiber H₁ v₀₁ hv₀₁_ne (algebraMap R₀ R₁ π₀) (tPrimeExp F t 𝔭) NW' := by
  intro hcard1 Q _ R₀ R₁ π₀ H₁ v₀₁ j NW'
  obtain ⟨hOE_ofV, hto_ofV, hof_toV⟩ := ofNonsplitSubmodule_oe_stable_and_inv (U := V) hσ hcard1 Q
  obtain ⟨hOE_ofW, hto_ofW, hof_toW⟩ :=
    ofNonsplitSubmodule_oe_stable_and_inv (U := orthComplement H v₀) hσ hcard1 Q
  have hcomap_NW' : NW'.comap (j.toLinearMap.restrictScalars R₁) =
      toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q NW hNW_OE := by
    ext x
    simp only [NW', Submodule.mem_comap, Submodule.mem_map, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ j.injective heq ▸ hu, fun hx ↦ ⟨x, hx, rfl⟩⟩
  refine
    { toFun := fun ⟨Λ, hOE, ⟨hsp, hf⟩, hsd, hv, hpr⟩ ↦ ⟨toNonsplitSubmodule hσ hcard1 Q Λ hOE, ?_⟩
      invFun := fun ⟨Λ₁, hsd₁, hv₁, hpr₁⟩ ↦ ⟨ofNonsplitSubmodule hσ hcard1 Q Λ₁, ?_⟩
      left_inv := fun ⟨Λ, hOE, _, _, _, _⟩ ↦ Subtype.ext (hof_toV Λ hOE)
      right_inv := fun ⟨Λ₁, _, _, _⟩ ↦ Subtype.ext (hto_ofV Λ₁ (hOE_ofV Λ₁)) }
  · rw [mem_inertDVRFiber_iff]
    refine ⟨⟨(full_local_iff_isFullLocal hσ hcard1 Q hOE).mp ⟨hsp, hf⟩, ?_⟩,
      (mem_toNonsplitSubmodule_iff hσ hcard1 Q hOE).mpr ⟨_, hv, rfl⟩, ?_⟩
    · rw [← inert_unramified_dual_eq hσ H hinert Q hOE]
      ext x
      simp only [mem_toNonsplitSubmodule_iff, Set.mem_image, hsd]
    · rw [localInertProj_eq hσ H v₀ hv₀ t hinert hv₀₁_ne,
        span_image_eq_toNonsplitSubmodule hσ hcard1 Q hOE] at hpr
      have hpr_eq : (inertOrthProj H₁ v₀₁ hv₀₁_ne (algebraMap R₀ R₁ π₀) (tPrimeExp F t 𝔭)
          (toNonsplitSubmodule hσ hcard1 Q Λ hOE)).comap (j.toLinearMap.restrictScalars R₁) =
          toNonsplitSubmodule hσ hcard1 Q NW hNW_OE := by
        rw [← hto_ofW ((inertOrthProj H₁ v₀₁ hv₀₁_ne (algebraMap R₀ R₁ π₀) (tPrimeExp F t 𝔭)
          (toNonsplitSubmodule hσ hcard1 Q Λ hOE)).comap (j.toLinearMap.restrictScalars R₁))
          (hOE_ofW _)]
        ext x
        rw [mem_toNonsplitSubmodule_iff, mem_toNonsplitSubmodule_iff]
        exact ⟨fun ⟨y, hy, heq⟩ ↦ ⟨y, hpr ▸ hy, heq⟩,
          fun ⟨y, hy, heq⟩ ↦ ⟨y, hpr.symm ▸ hy, heq⟩⟩
      ext u
      simp only [NW', ← hpr_eq, Submodule.mem_map, Submodule.mem_comap,
        LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
      exact ⟨fun hu ↦ ⟨j.symm u, by rwa [j.apply_symm_apply], j.apply_symm_apply u⟩,
        fun ⟨_, hx, heq⟩ ↦ heq ▸ hx⟩
  · let hOE := hOE_ofV Λ₁
    have hto : toNonsplitSubmodule hσ hcard1 Q (ofNonsplitSubmodule hσ hcard1 Q Λ₁) hOE = Λ₁ :=
      hto_ofV Λ₁ hOE
    obtain ⟨hsp, hf⟩ :=
      (full_local_iff_isFullLocal hσ hcard1 Q hOE).mpr (by rw [hto]
                                                           exact hsd₁.1)
    refine ⟨hOE, ⟨hsp, hf⟩, ?_, ?_, ?_⟩
    · have hd : toNonsplitSubmodule hσ hcard1 Q
          (localHermitianDual H 𝔭 (ofNonsplitSubmodule hσ hcard1 Q Λ₁))
          (fun r _ hz ↦ localHermitianDual_oe_stable hσ H 𝔭 hOE r hz) =
          inertDual (nonSplitSpace hσ H hcard1 Q)
            (toNonsplitSubmodule hσ hcard1 Q (ofNonsplitSubmodule hσ hcard1 Q Λ₁) hOE) :=
        inert_unramified_dual_eq hσ H hinert Q hOE
      have hd' : toNonsplitSubmodule hσ hcard1 Q
          (localHermitianDual H 𝔭 (ofNonsplitSubmodule hσ hcard1 Q Λ₁))
          (fun r _ hz ↦ localHermitianDual_oe_stable hσ H 𝔭 hOE r hz) =
          toNonsplitSubmodule hσ hcard1 Q (ofNonsplitSubmodule hσ hcard1 Q Λ₁) hOE := by
        calc _ = inertDual (nonSplitSpace hσ H hcard1 Q) Λ₁ := by rw [hd, hto]
          _ = Λ₁ := hsd₁.2
          _ = _ := hto.symm
      have hap := congrArg (ofNonsplitSubmodule (V := V) hσ hcard1 Q) hd'
      rwa [hof_toV _ (fun r _ hz ↦ localHermitianDual_oe_stable hσ H 𝔭 hOE r hz),
        hof_toV _ hOE] at hap
    · rwa [mem_ofNonsplitSubmodule_iff]
    · rw [localInertProj_eq hσ H v₀ hv₀ t hinert hv₀₁_ne,
        span_image_eq_toNonsplitSubmodule hσ hcard1 Q hOE, hto, hpr₁, hcomap_NW',
        hof_toW NW hNW_OE]

/-- **Exact Odd-Inert Local Fiber Count (Even Valuation `2m`)**. -/
theorem natCard_inertLocalFiber_even {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {n : ℕ} (hn2 : 2 ≤ n) (hn : Module.finrank E V = n)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h2_not : (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    (hinert : IsInertPrime F E 𝔭) {m : ℕ} (hexp : tPrimeExp F t 𝔭 = 2 * m)
    {NW : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)}
    (hNW_OE : ∀ (r : 𝓞 E) (y : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀), y ∈ NW →
      (((LinearMap.lsmul E (orthComplement H v₀) (algebraMap (𝓞 E) E r)).restrictScalars
        F).baseChange (𝔭.adicCompletion F)) y ∈ NW)
    (hNW_span : Submodule.span (𝔭.adicCompletion F)
      (NW : Set (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)) = ⊤)
    (hNW_fin : Module.Finite (𝔭.adicCompletionIntegers F) NW)
    (hNW_sd : localHermitianDual (orthComplementSpace H v₀ hv₀) 𝔭 NW = NW) :
    Finite (InertLocalFiber hσ H v₀ hv₀ t hinert NW) ∧
      (Nat.card (InertLocalFiber hσ H v₀ hv₀ t hinert NW) : ℤ) =
        1 + ∑ s ∈ Finset.range m,
          (Ideal.absNorm 𝔭.asIdeal : ℤ) ^ ((2 * s + 1) * (n - 1)) *
            ((Ideal.absNorm 𝔭.asIdeal : ℤ) ^ (n - 1) - (-1 : ℤ) ^ (n - 1)) := by
  obtain ⟨hπ₀, hfin_res, hv₀₁_ne, u_t, hu_t, hv₀₁_form₀⟩ :=
    inert_vec_unit_form hσ H hv₀ ht_ne hv₀_quad hinert
  let Q := inertCanonQ (F := F) (E := E) 𝔭
  have : Q.asIdeal.LiesOver 𝔭.asIdeal := inertCanonQ_liesOver 𝔭
  have : Finite (IsLocalRing.ResidueField (Q.adicCompletionIntegers E)) := hfin_res
  have hcard1 := ((isInertPrime_def F E 𝔭).mp hinert).2
  let K₁ := Q.adicCompletion E
  let R₁ := Q.adicCompletionIntegers E
  let π₀ := (IsDiscreteValuationRing.exists_irreducible (𝔭.adicCompletionIntegers F)).choose
  obtain ⟨hfix, hπ₁_irr, hquad_res, hfix_card, hnorm_surj⟩ :=
    inert_local_ring_props hσ hinert Q hπ₀
  obtain ⟨hσR_inv, hσ_compat, _, hσm⟩ := nonsplitInvolution_props hσ hcard1 Q
  have h2_unit : IsUnit (2 : 𝔭.adicCompletionIntegers F) := by
    simpa only [map_ofNat] using
      (𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) 2).mpr h2_not
  let H₁ := nonSplitSpace hσ H hcard1 Q
  let v₀₁ := nonsplitVecEquiv (V := V) hσ hcard1 Q ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀)
  have hv₀₁_form : H₁.form v₀₁ v₀₁ =
      algebraMap R₁ K₁ ((algebraMap _ R₁ π₀) ^ (2 * m) * algebraMap _ R₁ u_t) := by
    rwa [← hexp]
  let j := inertOrthEquiv hσ H v₀ hv₀ hcard1 Q
  obtain ⟨_, _, hjf⟩ := inertOrthEquiv_tmul_and_form hσ H v₀ hv₀ hcard1 Q hv₀₁_ne
  let NW₁ := toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q NW hNW_OE
  let NW' := NW₁.map (j.toLinearMap.restrictScalars R₁)
  have hcomap_NW' : NW'.comap (j.toLinearMap.restrictScalars R₁) = NW₁ := by
    ext x
    simp only [NW', Submodule.mem_comap, Submodule.mem_map, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ j.injective heq ▸ hu, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hNW₁_sd : IsInertUnimodular (nonSplitSpace hσ (orthComplementSpace H v₀ hv₀) hcard1 Q) NW₁ :=
    ⟨(full_local_iff_isFullLocal hσ hcard1 Q hNW_OE).mp ⟨hNW_span, hNW_fin⟩, by
      rw [← inert_unramified_dual_eq hσ (orthComplementSpace H v₀ hv₀) hinert Q hNW_OE]
      ext x
      simp only [NW₁, mem_toNonsplitSubmodule_iff, Set.mem_image, hNW_sd]⟩
  have hNW'_sd : IsInertUnimodular (orthComplementSpace H₁ v₀₁ hv₀₁_ne) NW' :=
    (inertDual_comap_equiv _ _ j hjf NW').2.2.1.mp (hcomap_NW'.symm ▸ hNW₁_sd)
  have hd : Module.finrank K₁ (orthComplement H₁ v₀₁) = n - 1 := by
    have h1 := finrank_orthComplement_add_one H₁ hv₀₁_ne
    change Module.finrank K₁ (orthComplement H₁ v₀₁) + 1 = Module.finrank K₁ (K₁ ⊗[E] V) at h1
    rw [Module.finrank_baseChange, hn] at h1
    omega
  let eqv := inertLocalFiberEquiv hσ H v₀ hv₀ t hinert hv₀₁_ne hNW_OE
  obtain ⟨hfin_dvr, hcard_dvr⟩ := natCard_inertDVRFiber_even hσR_inv hσ_compat hfix hπ₀ hπ₁_irr
    hu_t hσm hquad_res h2_unit hnorm_surj H₁ hv₀₁_ne (by omega : 1 ≤ n - 1) hd m hv₀₁_form hNW'_sd
  have hfin_fib : Finite (InertLocalFiber hσ H v₀ hv₀ t hinert NW) :=
    @Finite.of_equiv _ _ (hexp ▸ hfin_dvr) eqv.symm
  refine ⟨hfin_fib, ?_⟩
  rw [Nat.card_congr eqv, hexp, hcard_dvr, hfix_card]

/-- **Exact Odd-Inert Local Fiber Count (Odd Valuation `2m + 1`)**. -/
theorem natCard_inertLocalFiber_odd {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {n : ℕ} (hn2 : 2 ≤ n) (hn : Module.finrank E V = n)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) {t : 𝓞 F} (ht_ne : t ≠ 0)
    (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h2_not : (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    (hinert : IsInertPrime F E 𝔭) {m : ℕ} (hexp : tPrimeExp F t 𝔭 = 2 * m + 1)
    {NW : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)}
    (hNW_OE : ∀ (r : 𝓞 E) (y : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀), y ∈ NW →
      (((LinearMap.lsmul E (orthComplement H v₀) (algebraMap (𝓞 E) E r)).restrictScalars
        F).baseChange (𝔭.adicCompletion F)) y ∈ NW)
    (hNW_span : Submodule.span (𝔭.adicCompletion F)
      (NW : Set (𝔭.adicCompletion F ⊗[F] orthComplement H v₀)) = ⊤)
    (hNW_fin : Module.Finite (𝔭.adicCompletionIntegers F) NW)
    (hNW_le : NW ≤ localHermitianDual (orthComplementSpace H v₀ hv₀) 𝔭 NW)
    (hNW_smul : Ideal.map (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F)) 𝔭.asIdeal •
      localHermitianDual (orthComplementSpace H v₀ hv₀) 𝔭 NW ≤ NW)
    (hNW_card : Nat.card (↥(localHermitianDual (orthComplementSpace H v₀ hv₀) 𝔭 NW) ⧸
      NW.comap (localHermitianDual (orthComplementSpace H v₀ hv₀) 𝔭 NW).subtype) =
      (Ideal.absNorm 𝔭.asIdeal) ^ 2) :
    Finite (InertLocalFiber hσ H v₀ hv₀ t hinert NW) ∧
      (Nat.card (InertLocalFiber hσ H v₀ hv₀ t hinert NW) : ℤ) =
        ∑ s ∈ Finset.range (m + 1),
          ((Ideal.absNorm 𝔭.asIdeal : ℤ) + 1) *
            (Ideal.absNorm 𝔭.asIdeal : ℤ) ^ (2 * s * (n - 1)) := by
  obtain ⟨hπ₀, hfin_res, hv₀₁_ne, u_t, hu_t, hv₀₁_form₀⟩ :=
    inert_vec_unit_form hσ H hv₀ ht_ne hv₀_quad hinert
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  have hcard1 := ((isInertPrime_def F E 𝔭).mp hinert).2
  let Q := inertCanonQ (F := F) (E := E) 𝔭
  have : Q.asIdeal.LiesOver 𝔭.asIdeal := inertCanonQ_liesOver 𝔭
  have : Finite (IsLocalRing.ResidueField (Q.adicCompletionIntegers E)) := hfin_res
  let K₁ := Q.adicCompletion E
  let R₁ := Q.adicCompletionIntegers E
  let π₀ := (IsDiscreteValuationRing.exists_irreducible R₀).choose
  obtain ⟨hfix, hπ₁_irr, hquad_res, hfix_card, hnorm_surj⟩ :=
    inert_local_ring_props hσ hinert Q hπ₀
  obtain ⟨hσR_inv, hσ_compat, _, hσm⟩ := nonsplitInvolution_props hσ hcard1 Q
  have h2_unit : IsUnit (2 : R₀) := by
    simpa only [map_ofNat] using
      (𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) 2).mpr h2_not
  let H₁ := nonSplitSpace hσ H hcard1 Q
  let HW := orthComplementSpace H v₀ hv₀
  let eW := nonsplitVecEquiv (V := orthComplement H v₀) hσ hcard1 Q
  let v₀₁ := nonsplitVecEquiv (V := V) hσ hcard1 Q ((1 : K₀) ⊗ₜ[F] v₀)
  have hv₀₁_form : H₁.form v₀₁ v₀₁ =
      algebraMap R₁ K₁ ((algebraMap R₀ R₁ π₀) ^ (2 * m + 1) * algebraMap R₀ R₁ u_t) := by
    rwa [← hexp]
  let j := inertOrthEquiv hσ H v₀ hv₀ hcard1 Q
  obtain ⟨_, _, hjf⟩ := inertOrthEquiv_tmul_and_form hσ H v₀ hv₀ hcard1 Q hv₀₁_ne
  let NW₁ := toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q NW hNW_OE
  let NW' := NW₁.map (j.toLinearMap.restrictScalars R₁)
  have hcomap_NW' : NW'.comap (j.toLinearMap.restrictScalars R₁) = NW₁ := by
    ext x
    simp only [NW', Submodule.mem_comap, Submodule.mem_map, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ j.injective heq ▸ hu, fun hx ↦ ⟨x, hx, rfl⟩⟩
  let D_loc := localHermitianDual HW 𝔭 NW
  have hD_OE : ∀ (r : 𝓞 E) (y : K₀ ⊗[F] orthComplement H v₀), y ∈ D_loc →
      (((LinearMap.lsmul E (orthComplement H v₀) (algebraMap (𝓞 E) E r)).restrictScalars
        F).baseChange K₀) y ∈ D_loc :=
    fun r _ hz ↦ localHermitianDual_oe_stable hσ HW 𝔭 hNW_OE r hz
  have hD_eq : inertDual (nonSplitSpace hσ HW hcard1 Q) NW₁ =
      toNonsplitSubmodule (V := orthComplement H v₀) hσ hcard1 Q D_loc hD_OE :=
    (inert_unramified_dual_eq hσ HW hinert Q hNW_OE).symm
  have hNW₁_alm : IsAlmostUnimodular (nonSplitSpace hσ HW hcard1 Q)
      (algebraMap R₀ R₁ π₀) NW₁ := by
    refine ⟨(full_local_iff_isFullLocal hσ hcard1 Q hNW_OE).mp ⟨hNW_span, hNW_fin⟩,
      ?_, ?_, ?_⟩
    · rw [hD_eq]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q hNW_OE).mp hx
      exact (mem_toNonsplitSubmodule_iff hσ hcard1 Q hD_OE).mpr ⟨y, hNW_le hy, rfl⟩
    · rw [hD_eq]
      intro x hx
      obtain ⟨u, hu, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
      obtain ⟨d, hd, rfl⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q hD_OE).mp hu
      rw [𝔭.map_asIdeal_adicCompletionIntegers, hπ₀.maximalIdeal_eq] at hNW_smul
      have hd' : π₀ • d ∈ NW :=
        hNW_smul (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self π₀) hd)
      refine (mem_toNonsplitSubmodule_iff hσ hcard1 Q hNW_OE).mpr ⟨π₀ • d, hd', ?_⟩
      change eW ((π₀ : K₀) • d) = ((algebraMap R₀ R₁ π₀ : R₁) : K₁) • eW d
      rw [eW.map_smul, ← IsScalarTower.algebraMap_smul K₁ (π₀ : K₀),
        HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
        HeightOneSpectrum.coe_adicCompletionIntegersExtension,
        HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
    · have hcard_res : Nat.card (IsLocalRing.ResidueField R₁) =
          (Ideal.absNorm 𝔭.asIdeal) ^ 2 := natCard_inert_residueField hinert Q
      rw [hcard_res, ← hNW_card, hD_eq]
      let D_ns := toNonsplitSubmodule hσ hcard1 Q D_loc hD_OE
      let eD : ↥D_loc ≃+ ↥D_ns :=
        { toFun := fun z ↦ ⟨eW z.1, (mem_toNonsplitSubmodule_iff hσ hcard1 Q hD_OE).mpr
            ⟨z.1, z.2, rfl⟩⟩
          invFun := fun x ↦ ⟨eW.symm x.1, by
            obtain ⟨z', hz', heq⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q hD_OE).mp x.2
            exact eW.injective (heq.trans (eW.apply_symm_apply x.1).symm) ▸ hz'⟩
          left_inv := fun z ↦ Subtype.ext (eW.symm_apply_apply z.1)
          right_inv := fun x ↦ Subtype.ext (eW.apply_symm_apply x.1)
          map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add eW z₁.1 z₂.1) }
      let qEqv : (↥D_loc ⧸ NW.comap D_loc.subtype) ≃ (↥D_ns ⧸ NW₁.comap D_ns.subtype) :=
        Quotient.congr eD.toEquiv fun z₁ z₂ ↦ by
          rw [Submodule.quotientRel_def, Submodule.quotientRel_def]
          change z₁.1 - z₂.1 ∈ NW ↔ eW z₁.1 - eW z₂.1 ∈ NW₁
          rw [← map_sub eW, mem_toNonsplitSubmodule_iff]
          exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨w, hw, heq⟩ ↦ eW.injective heq ▸ hw⟩
      exact (Nat.card_congr qEqv).symm
  have hNW'_alm : IsAlmostUnimodular (orthComplementSpace H₁ v₀₁ hv₀₁_ne)
      (algebraMap R₀ R₁ π₀) NW' :=
    ((inertDual_comap_equiv _ _ j hjf NW').2.2.2 _).mp (hcomap_NW'.symm ▸ hNW₁_alm)
  have hd : Module.finrank K₁ (orthComplement H₁ v₀₁) = n - 1 := by
    have h1 := finrank_orthComplement_add_one H₁ hv₀₁_ne
    change Module.finrank K₁ (orthComplement H₁ v₀₁) + 1 = Module.finrank K₁ (K₁ ⊗[E] V) at h1
    rw [Module.finrank_baseChange, hn] at h1
    omega
  let eqv := inertLocalFiberEquiv hσ H v₀ hv₀ t hinert hv₀₁_ne hNW_OE
  obtain ⟨hfin_dvr, hcard_dvr⟩ := natCard_inertDVRFiber_odd hσR_inv hσ_compat hfix hπ₀ hπ₁_irr
    hu_t hσm hquad_res h2_unit hnorm_surj H₁ hv₀₁_ne (by omega : 1 ≤ n - 1) hd m hv₀₁_form hNW'_alm
  have hfin_fib : Finite (InertLocalFiber hσ H v₀ hv₀ t hinert NW) :=
    @Finite.of_equiv _ _ (hexp ▸ hfin_dvr) eqv.symm
  refine ⟨hfin_fib, ?_⟩
  rw [Nat.card_congr eqv, hexp, hcard_dvr, hfix_card]

end InertLocalFibers


end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.SplitFiberLattices
