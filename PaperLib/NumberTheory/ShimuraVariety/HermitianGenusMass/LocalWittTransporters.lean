/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.SemilocalFiberLattices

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
# Local Witt Transporters, Jacobson Reflections, and Adic Commensurability

Building on `SemilocalFiberLattices` and following Jacobson (*Duke Math. J.* **7** (1940), 564–573),
Jacobowitz (*Amer. J. Math.* **84** (1962), 441–465), and Shimura (CBMS **93**, 1997, §17), this
module proves `exists_nonsplit_localAdicUnitary_vec`,
`exists_nonSplit_localAdicTransporter_of_notMem`, `exists_oddInert_localAdicUnitary_of_qsd`,
`commensurable_of_full_local_submodule`, `ofNonsplitSubmodule_oe_stable_and_inv`, and
`full_local_iff_isFullLocal` (`0` megatheorems).

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing
  GenusInvariance
  AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual QuasiDualGenus
  LocalFiberCounts InertLatticeProjection InertFiberCounts InertCongruenceCounts
  SplitCongruenceCounts LocalCongruenceCounts UnitLatticeSplitting SemilocalFiberLattices
open scoped AdicCompletionExtension Matrix NumberField Pointwise TensorProduct ValuativeRel
  WithZero nonZeroDivisors AdicLatticeGluing GenusInvariance AdicHermitianGenus HermitianWittHasse
  LevelGenusMass QuasiSelfDual QuasiDualGenus LocalFiberCounts InertLatticeProjection
  InertFiberCounts InertCongruenceCounts SplitCongruenceCounts LocalCongruenceCounts
  UnitLatticeSplitting SemilocalFiberLattices

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LocalWittTransporters
/-! ### 1. Non-Split Local Witt Realization, Jacobson Reflections, and Odd Inert Transitivity -/

section NonSplitWittTransporters

private theorem isUnit_iff_notMem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {x : R} : IsUnit x ↔ x ∉ IsLocalRing.maximalIdeal R :=
  (not_iff_comm.mp (IsLocalRing.mem_maximalIdeal x).symm).symm

/-- **Local Norm-`t` Vector Realization at Non-Split Primes**: at any ramified or inert prime `𝔭`
in `E / F`, under `2 ≤ n`, `hndyad`, `hT`, `hqsd`, and `t - 1 ∈ badModulusIdeal F E T`, there exists
`g ∈ localAdicUnitary H 𝔭` carrying a vector of `adicBaseLattice F 𝔭 L` to `1 ⊗ₜ v₀`. -/
theorem exists_nonsplit_localAdicUnitary_vec
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (hndyad : ∀ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {n : ℕ} (hn2 : 2 ≤ n) (hn : Module.finrank E V = n)
    {T : Finset (HeightOneSpectrum (𝓞 F))} (hT : IsOddInert F E T)
    {L : Submodule (𝓞 E) V} (hfull : IsFullOELattice (E := E) L)
    (hqsd : IsQuasiUnimodular H T L)
    {t : 𝓞 F} (ht_ne : t ≠ 0) (ht_mod : t - 1 ∈ badModulusIdeal F E T)
    {v₀ : V} (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hns : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E ∨ IsInertPrime F E 𝔭) :
    ∃ g : localAdicUnitary H 𝔭,
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀ ∈
        (adicBaseLattice F 𝔭 L).map
          (g.1.toLinearMap.restrictScalars (𝔭.adicCompletionIntegers F)) := by
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  have hcard1 := nonSplit_card_eq_one hns
  obtain ⟨Q, hQ_under⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) 𝔭
  have : Q.asIdeal.LiesOver 𝔭.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hQ_under
  let K₁ := Q.adicCompletion E
  let R₁ := Q.adicCompletionIntegers E
  let eV := nonsplitVecEquiv (V := V) hσ hcard1 Q
  let H₁ := nonSplitSpace hσ H hcard1 Q
  obtain ⟨hσQ_ne, _, _, hquadK⟩ := nonsplitLocalAut_props hσ hcard1 Q
  obtain ⟨_, hquad_eq⟩ := nonSplitSpace_symm_and_quad hσ H hcard1 Q
  have hex_z : ∃ z ∈ adicBaseLattice F 𝔭 L,
      H.quadFForm.baseChange K₀ z = algebraMap F K₀ (algebraMap (𝓞 F) F t) := by
    by_cases hbad : 𝔭 ∈ badModulusFinset F E T
    · have ht_p : t - 1 ∈ 𝔭.asIdeal := badModulusIdeal_le_of_mem hbad ht_mod
      have hcard_pos : 0 < Nat.card {c : ↥L ⧸
          (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L).comap L.subtype //
          ∃ s : 𝓞 F, s - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F s} := by
        have hq_gt1 : (1 : ℚ) < Ideal.absNorm 𝔭.asIdeal := by
          exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
        have hq_ge2 : (2 : ℚ) ≤ Ideal.absNorm 𝔭.asIdeal := by
          have := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
          exact_mod_cast (by omega : 2 ≤ _)
        have hlcf_pos : 0 < localCongruenceFactor hσ H T n 𝔭 := by
          by_cases hmT : 𝔭 ∈ T
          · rw [localCongruenceFactor_of_mem hσ H n hmT]
            have h1 : (-1 : ℚ) ^ (n - 1) * ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (n - 1))⁻¹ ≤
                ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (n - 1))⁻¹ := by
              have hle : (-1 : ℚ) ^ (n - 1) ≤ 1 := by
                rcases Nat.even_or_odd' (n - 1) with ⟨k₀, hk₀ | hk₀⟩
                · simp [hk₀, pow_mul]
                · simp [hk₀, pow_add, pow_mul]
              exact mul_le_of_le_one_left (by positivity) hle
            have hpow : (2 : ℚ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (n - 1) :=
              le_trans hq_ge2 (le_self_pow₀ (by linarith) (by omega))
            have hinv : ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (n - 1))⁻¹ < 1 :=
              inv_lt_one_of_one_lt₀ (by linarith)
            linarith
          · by_cases hram : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E
            · rw [localCongruenceFactor_of_ramified hσ H n hmT hram]
              dsimp only
              set uSign : ℤˣ := cmMinusOneLocalSign F E hσ 𝔭 ^ (n / 2) *
                cmSpaceLocalInv H hσ 𝔭
              set ε : ℚ :=
                (((cmMinusOneLocalSign F E hσ 𝔭 : ℤ) ^ (n / 2) *
                  (cmSpaceLocalInv H hσ 𝔭 : ℤ) : ℤ) : ℚ)
              have heps_or : ε = 1 ∨ ε = -1 := by
                have hu : ((uSign : ℤ) : ℚ) = ε := by simp [uSign, ε]
                rw [← hu]
                rcases Int.units_eq_one_or uSign with h | h
                · left
                  rw [h]
                  norm_num
                · right
                  rw [h]
                  norm_num
              split_ifs with hev
              · have hpow : (2 : ℚ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (n / 2) :=
                  le_trans hq_ge2 (le_self_pow₀ (by linarith) (by omega))
                have hinv : ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (n / 2))⁻¹ < 1 :=
                  inv_lt_one_of_one_lt₀ (by linarith)
                have hpos : (0 : ℚ) < ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (n / 2))⁻¹ := by
                  positivity
                rcases heps_or with h1 | h1
                · rw [h1]
                  linarith
                · rw [h1]
                  linarith
              · have hn3 : 3 ≤ n := by
                  obtain ⟨m₀, hm₀⟩ := Nat.not_even_iff_odd.mp hev
                  omega
                have hpow : (2 : ℚ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ ((n - 1) / 2) :=
                  le_trans hq_ge2 (le_self_pow₀ (by linarith) (by omega))
                have hinv : ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ ((n - 1) / 2))⁻¹ < 1 :=
                  inv_lt_one_of_one_lt₀ (by linarith)
                have hpos : (0 : ℚ) < ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ ((n - 1) / 2))⁻¹ := by
                  positivity
                rcases heps_or with h1 | h1
                · rw [h1]
                  linarith
                · rw [h1]
                  linarith
            · rw [localCongruenceFactor_of_unramified hσ H n hmT hram]
              have hle1 : (cmPrimeChar F E 𝔭 : ℚ) ^ n ≤ 1 := by
                have habs : |(cmPrimeChar F E 𝔭 : ℚ)| ≤ 1 := by
                  exact_mod_cast abs_cmPrimeChar_le_one F E 𝔭
                exact (le_abs_self _).trans (by rw [abs_pow]
                                                exact pow_le_one₀ (abs_nonneg _) habs)
              have hpow : (2 : ℚ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ n :=
                le_trans hq_ge2 (le_self_pow₀ (by linarith) (by omega))
              have hinv : ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ n)⁻¹ < 1 :=
                inv_lt_one_of_one_lt₀ (by linarith)
              have hmul : (cmPrimeChar F E 𝔭 : ℚ) ^ n * ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ n)⁻¹ ≤
                  ((Ideal.absNorm 𝔭.asIdeal : ℚ) ^ n)⁻¹ :=
                mul_le_of_le_one_left (by positivity) hle1
              linarith
        have hcard_Q : ((Nat.card {c : ↥L ⧸
            (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L).comap L.subtype //
            ∃ s : 𝓞 F, s - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F s} : ℕ) : ℚ) =
            (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (2 * n - 1) * localCongruenceFactor hσ H T n 𝔭 := by
          by_cases hmT : 𝔭 ∈ T
          · exact natCard_unitNormCosets_prime_of_mem hσ H (by omega) hn hT hfull hqsd hmT
          · rcases hns with hram | hinert
            · exact natCard_unitNormCosets_prime_of_ramified hσ H (by omega) hn hfull hqsd hmT
                hram (hndyad 𝔭 hram)
            · exact natCard_unitNormCosets_prime_of_inert hσ H (by omega) hn hfull hqsd hmT hinert
        have hpos_Q : (0 : ℚ) < (Ideal.absNorm 𝔭.asIdeal : ℚ) ^ (2 * n - 1) *
            localCongruenceFactor hσ H T n 𝔭 := mul_pos (by positivity) hlcf_pos
        rw [← hcard_Q] at hpos_Q
        exact_mod_cast hpos_Q
      have hne_sub : Nonempty {c : ↥L ⧸
          (Ideal.map (algebraMap (𝓞 F) (𝓞 E)) 𝔭.asIdeal • L).comap L.subtype //
          ∃ s : 𝓞 F, s - 1 ∈ 𝔭.asIdeal ∧ H.quadFForm c.out.1 = algebraMap (𝓞 F) F s} :=
        (Nat.card_pos_iff.mp hcard_pos).1
      obtain ⟨⟨c, s, hs_p, hcs⟩⟩ := hne_sub
      have ht_not : t ∉ 𝔭.asIdeal := fun hm ↦
        𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
          (by simpa only [sub_sub_cancel] using 𝔭.asIdeal.sub_mem hm ht_p))
      have hs_not : s ∉ 𝔭.asIdeal := fun hm ↦
        𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
          (by simpa only [sub_sub_cancel] using 𝔭.asIdeal.sub_mem hm hs_p))
      by_cases h2 : (2 : 𝓞 F) ∉ 𝔭.asIdeal
      · obtain ⟨ct, hct_ne, hct_sq⟩ := exists_local_square_of_one_sub_mem h2 ht_p
        obtain ⟨cs, hcs_ne, hcs_sq⟩ := exists_local_square_of_one_sub_mem h2 hs_p
        have hv_sq : ∀ (r : 𝓞 F) (cr : K₀), r ∉ 𝔭.asIdeal →
            algebraMap F K₀ (algebraMap (𝓞 F) F r) = cr ^ 2 → Valued.v cr = 1 :=
          fun r cr hr hcr ↦ by
            have hv1 : Valued.v (cr ^ 2) = 1 := by
              obtain ⟨ur, hur⟩ :=
                (𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) r).mpr hr
              rw [← hcr,
                𝔭.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers r, ← hur]
              exact (HeightOneSpectrum.adicCompletionIntegers.integers F 𝔭).valuation_unit ur
            rw [sq, map_mul] at hv1
            exact le_antisymm (mul_self_le_one_iff.mp hv1.le) (one_le_mul_self_iff.mp hv1.ge)
        have hratio_mem : ct * cs⁻¹ ∈ R₀ := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr
          (by rw [map_mul, map_inv₀, hv_sq t ct ht_not hct_sq, hv_sq s cs hs_not hcs_sq, inv_one,
                mul_one])
        refine ⟨(⟨ct * cs⁻¹, hratio_mem⟩ : R₀) • ((1 : K₀) ⊗ₜ[F] c.out.1),
          (adicBaseLattice F 𝔭 L).smul_mem _ (Submodule.subset_span ⟨c.out.1, c.out.2, rfl⟩), ?_⟩
        change H.quadFForm.baseChange K₀ ((ct * cs⁻¹) • ((1 : K₀) ⊗ₜ[F] c.out.1)) = _
        rw [QuadraticMap.map_smul, QuadraticForm.baseChange_tmul, hcs, smul_eq_mul, one_mul,
          Algebra.smul_def, mul_one, hcs_sq, hct_sq]
        field_simp [hcs_ne]
      · rw [not_not] at h2
        have hinert : IsInertPrime F E 𝔭 :=
          hns.resolve_left fun hram ↦ hndyad 𝔭 hram h2
        obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible R₀
        have : Finite (IsLocalRing.ResidueField R₁) :=
          have : Finite (𝓞 E ⧸ Q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
          Finite.of_equiv _ (Q.residueFieldEquivAdicCompletionIntegers (K := E)).toEquiv
        obtain ⟨_, _, _, _, hnorm_surj⟩ := inert_local_ring_props hσ hinert Q hπ₀
        obtain ⟨ut, hut⟩ := (𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) t).mpr ht_not
        obtain ⟨us, hus⟩ := (𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) s).mpr hs_not
        obtain ⟨c₁, _, hc₁⟩ := hnorm_surj (↑(ut * us⁻¹)) (ut * us⁻¹).isUnit
        let Λ₁ := toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 L)
          (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 L r hz)
        have hcx : c₁ • eV ((1 : K₀) ⊗ₜ[F] c.out.1) ∈ Λ₁ :=
          Λ₁.smul_mem c₁ ((mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mpr
            ⟨_, Submodule.subset_span ⟨c.out.1, c.out.2, rfl⟩, rfl⟩)
        obtain ⟨z, hzL, hz_eq⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mp hcx
        refine ⟨z, hzL, ?_⟩
        rw [← hquad_eq z, hz_eq]
        apply (algebraMap K₀ K₁).injective
        rw [H₁.algebraMap_quadFForm hσQ_ne, ← algebraMap_smul K₁ c₁, H₁.form_smul_left,
          H₁.form_smul_right, (nonsplitInvolution_props hσ hcard1 Q).2.1, ← mul_assoc,
          ← map_mul, hc₁, ← H₁.algebraMap_quadFForm hσQ_ne, hquad_eq,
          QuadraticForm.baseChange_tmul, hcs, one_mul, Algebra.smul_def, mul_one]
        have hutK : algebraMap F K₀ (algebraMap (𝓞 F) F t) = ((ut : R₀) : K₀) :=
          (𝔭.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers t).trans
            (congrArg Subtype.val hut.symm)
        have husK : algebraMap F K₀ (algebraMap (𝓞 F) F s) = ((us : R₀) : K₀) :=
          (𝔭.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers s).trans
            (congrArg Subtype.val hus.symm)
        have hcoe_r : ((algebraMap R₀ R₁ (↑(ut * us⁻¹) : R₀) : R₁) : K₁) =
            algebraMap K₀ K₁ (((ut : R₀) : K₀) * (((us⁻¹ : R₀ˣ) : R₀) : K₀)) := by
          rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
            HeightOneSpectrum.coe_adicCompletionIntegersExtension,
            HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
          rfl
        have hus_inv : (((us⁻¹ : R₀ˣ) : R₀) : K₀) * ((us : R₀) : K₀) = 1 :=
          congrArg Subtype.val us.inv_mul
        change ((algebraMap R₀ R₁ (↑(ut * us⁻¹) : R₀) : R₁) : K₁) *
          algebraMap K₀ K₁ (algebraMap F K₀ (algebraMap (𝓞 F) F s)) = _
        rw [hcoe_r, husK, hutK, ← map_mul, mul_assoc, hus_inv, mul_one]
    · have hnot_ram : 𝔭 ∉ TauCeti.NumberField.ramifiedSupport F E :=
        fun hr ↦ hbad (mem_badModulusFinset.mpr (Or.inl (Or.inl hr)))
      have h2_not : (2 : 𝓞 F) ∉ 𝔭.asIdeal :=
        fun h2 ↦ hbad (mem_badModulusFinset.mpr (Or.inl (Or.inr h2)))
      have hnot_T : 𝔭 ∉ T := fun hm ↦ hbad (mem_badModulusFinset.mpr (Or.inr hm))
      have hinert : IsInertPrime F E 𝔭 := hns.resolve_left hnot_ram
      obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible R₀
      have : Finite (IsLocalRing.ResidueField R₁) :=
        have : Finite (𝓞 E ⧸ Q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
        Finite.of_equiv _ (Q.residueFieldEquivAdicCompletionIntegers (K := E)).toEquiv
      obtain ⟨hfix, hπ₁_irr, hquad_res, _, hnorm_surj⟩ := inert_local_ring_props hσ hinert Q hπ₀
      obtain ⟨hσR_inv, hσ_compat, _, hσm⟩ := nonsplitInvolution_props hσ hcard1 Q
      have h2_unit : IsUnit (2 : R₀) := by
        simpa only [map_ofNat] using
          (𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) 2).mpr h2_not
      let Λ₁ := toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 L)
        (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 L r hz)
      have hΛ₁_sd : IsInertUnimodular H₁ Λ₁ := by
        refine ⟨isFullLocal_toNonsplit_adicBaseLattice hσ hcard1 Q hfull, ?_⟩
        rw [← inert_unramified_dual_eq hσ H hinert Q
          (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 L r hz)]
        have hsd_loc : localHermitianDual H 𝔭 (adicBaseLattice F 𝔭 L) = adicBaseLattice F 𝔭 L := by
          rw [← adicBaseLattice_cmHermitianDual_eq H hfull 𝔭]
          exact ((isQuasiUnimodular_def H T L).mp hqsd).2.1 𝔭 hnot_T
        ext x
        simp only [Λ₁, mem_toNonsplitSubmodule_iff, Set.mem_image, hsd_loc]
      have hrank₁ : Module.finrank K₁ (K₁ ⊗[E] V) = n := by rw [Module.finrank_baseChange, hn]
      obtain ⟨bN, hbN⟩ := inert_selfDual_basis hσR_inv hσ_compat hfix hπ₀ hπ₁_irr hσm hquad_res
        h2_unit hnorm_surj n H₁ hrank₁ hΛ₁_sd
      let t₀ : R₀ := algebraMap (𝓞 F) R₀ t
      have hex_sum : ∃ u₁ u₂ : R₀, IsUnit u₁ ∧ IsUnit u₂ ∧ u₁ + u₂ = t₀ := by
        by_cases h1 : IsUnit (t₀ - 1)
        · exact ⟨1, t₀ - 1, isUnit_one, h1, by ring⟩
        · refine ⟨-1, t₀ + 1, isUnit_one.neg,
            isUnit_iff_notMem_maximalIdeal.mpr fun hm ↦ ?_, by ring⟩
          have hm1 : t₀ - 1 ∈ IsLocalRing.maximalIdeal R₀ := (IsLocalRing.mem_maximalIdeal _).mpr h1
          have h2m : (2 : R₀) ∈ IsLocalRing.maximalIdeal R₀ := by
            simpa only [show (t₀ + 1) - (t₀ - 1) = (2 : R₀) by ring] using
              (IsLocalRing.maximalIdeal R₀).sub_mem hm hm1
          exact isUnit_iff_notMem_maximalIdeal.mp h2_unit h2m
      obtain ⟨u₁, u₂, hu₁, hu₂, hu_sum⟩ := hex_sum
      obtain ⟨c₁, _, hc₁⟩ := hnorm_surj u₁ hu₁
      obtain ⟨c₂, _, hc₂⟩ := hnorm_surj u₂ hu₂
      let i₀ : Fin n := ⟨0, by omega⟩
      let i₁ : Fin n := ⟨1, by omega⟩
      have hi_ne : i₀ ≠ i₁ := fun h ↦ by
        have := congrArg Fin.val h
        dsimp [i₀, i₁] at this
        omega
      obtain ⟨z, hzL, hz_eq⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mp
        (Λ₁.add_mem (Λ₁.smul_mem c₁ (bN i₀).2) (Λ₁.smul_mem c₂ (bN i₁).2))
      refine ⟨z, hzL, ?_⟩
      rw [← hquad_eq z, hz_eq]
      apply (algebraMap K₀ K₁).injective
      rw [H₁.algebraMap_quadFForm hσQ_ne, map_add H₁.form, LinearMap.add_apply, map_add, map_add,
        ← algebraMap_smul K₁ c₁, ← algebraMap_smul K₁ c₂,
        H₁.form_smul_left, H₁.form_smul_right, H₁.form_smul_left, H₁.form_smul_right,
        H₁.form_smul_left, H₁.form_smul_right, H₁.form_smul_left, H₁.form_smul_right,
        hbN i₀ i₀, ite_eq_left rfl, hbN i₁ i₁, ite_eq_left rfl,
        hbN i₀ i₁, ite_eq_right hi_ne, hbN i₁ i₀, ite_eq_right hi_ne.symm]
      simp only [mul_one, mul_zero, add_zero, zero_add]
      rw [hσ_compat, hσ_compat, ← map_mul, ← map_mul, hc₁, hc₂, ← map_add, ← map_add, hu_sum]
      change ((algebraMap R₀ R₁ t₀ : R₁) : K₁) = _
      rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
        HeightOneSpectrum.coe_adicCompletionIntegersExtension,
        HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra,
        𝔭.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers t]
      rfl
  obtain ⟨z, hzL, hz_quad⟩ := hex_z
  have htK₀_ne : algebraMap F K₀ (algebraMap (𝓞 F) F t) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr ht_ne)
  have hform_eq : H₁.form (eV z) (eV z) = H₁.form (eV ((1 : K₀) ⊗ₜ[F] v₀))
      (eV ((1 : K₀) ⊗ₜ[F] v₀)) := by
    rw [← H₁.algebraMap_quadFForm hσQ_ne, ← H₁.algebraMap_quadFForm hσQ_ne, hquad_eq, hquad_eq,
      hz_quad, QuadraticForm.baseChange_tmul, hv₀_quad, one_mul, Algebra.smul_def, mul_one]
  have hform_ne : H₁.form (eV z) (eV z) ≠ 0 := by
    rw [← H₁.algebraMap_quadFForm hσQ_ne, hquad_eq, hz_quad]
    exact (map_ne_zero (algebraMap K₀ K₁)).mpr htK₀_ne
  obtain ⟨g₁, hg₁_form, hg₁_apply⟩ :=
    exists_unitary_apply_eq_of_form_self_eq hσQ_ne H₁ hform_eq hform_ne
  obtain ⟨g, hg_eq⟩ := (nonSplit_unitary_iff hσ H hcard1 Q).2 g₁ hg₁_form
  exact ⟨g, Submodule.mem_map.mpr ⟨z, hzL, eV.injective ((hg_eq z).trans hg₁_apply)⟩⟩

private theorem nonSplit_orth_invariant {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    (q : (Q.adicCompletion E ⊗[E] V) ≃ₗ[Q.adicCompletion E] (Q.adicCompletion E ⊗[E] V))
    (hq_form : ∀ v₁ v₂, (nonSplitSpace hσ H hcard1 Q).form (q v₁) (q v₂) =
      (nonSplitSpace hσ H hcard1 Q).form v₁ v₂)
    {c' : Q.adicCompletion E} (hc'_ne : c' ≠ 0)
    (hqw : q (nonsplitVecEquiv hσ hcard1 Q ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀)) =
      c' • nonsplitVecEquiv hσ hcard1 Q ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀))
    (y : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀) :
    ∃ y' : 𝔭.adicCompletion F ⊗[F] orthComplement H v₀,
      (nonsplitVecEquiv hσ hcard1 Q).symm
        (q (nonsplitVecEquiv hσ hcard1 Q (orthInclAdic H v₀ 𝔭 y))) =
        orthInclAdic H v₀ 𝔭 y' := by
  let K₀ := 𝔭.adicCompletion F
  let K₁ := Q.adicCompletion E
  let eV := nonsplitVecEquiv (V := V) hσ hcard1 Q
  let H₁ := nonSplitSpace hσ H hcard1 Q
  let σQ := nonsplitLocalAut σ hcard1 Q
  let w : K₁ ⊗[E] V := eV ((1 : K₀) ⊗ₜ[F] v₀)
  let ι := orthInclAdic H v₀ 𝔭
  let pr := orthProjAdic H v₀ hv₀ 𝔭
  refine ⟨pr (eV.symm (q (eV (ι y)))), ?_⟩
  have hw_eq : w = (1 : K₁) ⊗ₜ[E] v₀ := by
    dsimp [w, eV]
    rw [nonsplitVecEquiv_tmul, map_one]
  have hform0 : H₁.form (q (eV (ι y))) w = 0 := by
    have hc'σ : σQ c' ≠ 0 := (map_ne_zero σQ.toRingEquiv.toRingHom).mpr hc'_ne
    apply mul_left_cancel₀ hc'σ
    rw [mul_zero, ← H₁.form_smul_right, ← hqw, hq_form]
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ ih₁ ih₂ => rw [map_add, map_add, map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
    | tmul c₀ u =>
      dsimp only [ι, eV, w]
      rw [orthInclAdic_tmul, nonsplitVecEquiv_tmul,
        nonsplitVecEquiv_tmul, map_one, nonSplitSpace_form_tmul, mem_orthComplement_iff.mp u.2,
        map_zero, mul_zero]
  set z₀ : K₀ ⊗[F] V := eV.symm (q (eV (ι y)))
  have hz₀ : H₁.form (eV z₀) w = 0 := by
    dsimp [z₀, eV]
    rw [LinearEquiv.apply_symm_apply]
    exact hform0
  have hlin : ∀ z' : K₀ ⊗[F] V, ∃ k : K₁, eV (z' - ι (pr z')) = k • w := fun z' ↦ by
    induction z' using TensorProduct.inductionOn with
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨k₁, hk₁⟩ := ih₁
      obtain ⟨k₂, hk₂⟩ := ih₂
      exact ⟨k₁ + k₂, by rw [show (z₁ + z₂) - ι (pr (z₁ + z₂)) = (z₁ - ι (pr z₁)) +
        (z₂ - ι (pr z₂)) by rw [map_add, map_add]
                            abel, map_add, hk₁, hk₂, add_smul]⟩
    | tmul c₀ u =>
      refine ⟨algebraMap K₀ K₁ c₀ * algebraMap E K₁ (H.form u v₀ / H.form v₀ v₀), ?_⟩
      have htm : c₀ ⊗ₜ[F] u - ι (pr (c₀ ⊗ₜ[F] u)) =
          c₀ ⊗ₜ[F] ((H.form u v₀ / H.form v₀ v₀) • v₀) := by
        dsimp only [ι, pr]
        rw [orthProjAdic_tmul_coe, ← TensorProduct.tmul_sub]
        congr 1
        abel
      rw [htm, hw_eq]
      dsimp only [eV]
      rw [nonsplitVecEquiv_tmul, TensorProduct.smul_tmul', ← TensorProduct.smul_tmul,
        Algebra.smul_def, smul_eq_mul, mul_one, mul_comm]
  obtain ⟨k, hk⟩ := hlin z₀
  have hpr_orth : H₁.form (eV (ι (pr z₀))) w = 0 := by
    set y₀ := pr z₀
    induction y₀ using TensorProduct.inductionOn with
    | add y₁ y₂ ih₁ ih₂ => rw [map_add, map_add, map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
    | tmul c₀ u =>
      dsimp only [ι, eV, w]
      rw [orthInclAdic_tmul, nonsplitVecEquiv_tmul,
        nonsplitVecEquiv_tmul, map_one, nonSplitSpace_form_tmul, mem_orthComplement_iff.mp u.2,
        map_zero, mul_zero]
  have hk_w : k * H₁.form w w = 0 := by
    rw [← H₁.form_smul_left, ← hk, map_sub, map_sub, LinearMap.sub_apply, hz₀, hpr_orth, sub_zero]
  have hww_ne : H₁.form w w ≠ 0 := by
    rw [hw_eq, nonSplitSpace_form_tmul, map_one, one_mul, one_mul]
    exact (map_ne_zero (algebraMap E K₁)).mpr hv₀
  rw [(mul_eq_zero.mp hk_w).resolve_right hww_ne, zero_smul] at hk
  exact sub_eq_zero.mp (eV.injective (hk.trans (by rw [map_zero])))

private theorem exists_jacobson_reflection {K₀ K₁ R₁ V₁ : Type*} [Field K₀] [Field K₁]
    [Algebra K₀ K₁]
    [CommRing R₁] [IsDomain R₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
    {σQ : K₁ ≃ₐ[K₀] K₁} {σR₁ : R₁ →+* R₁} (hσR_inv : Function.Involutive σR₁)
    (hσ_compat : ∀ r : R₁, σQ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    [AddCommGroup V₁] [Module K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (H₁ : CMHermitianSpace K₀ K₁ σQ V₁) {Λ₂ : Submodule R₁ V₁}
    (hΛ₂_int : ∀ x ∈ Λ₂, ∀ y ∈ Λ₂, H₁.form x y ∈ Set.range (algebraMap R₁ K₁))
    {u w : V₁} (hu_mem : u ∈ Λ₂) (hw_mem : w ∈ Λ₂) {t₁ α c : R₁}
    (hσ_t₁ : σR₁ t₁ = t₁) (hw_form : H₁.form w w = algebraMap R₁ K₁ t₁)
    (hu_form : H₁.form u u = algebraMap R₁ K₁ t₁) (hα : algebraMap R₁ K₁ α = H₁.form u w)
    (hc_norm : c * σR₁ c = 1) (hβ_unit : IsUnit (t₁ - σR₁ c * α)) :
    ∃ sEqv : V₁ ≃ₗ[K₁] V₁,
      (∀ v₁ v₂ : V₁, H₁.form (sEqv v₁) (sEqv v₂) = H₁.form v₁ v₂) ∧
      sEqv u = (algebraMap R₁ K₁ c) • w ∧
      (∀ v : V₁, sEqv v ∈ Λ₂ ↔ v ∈ Λ₂) := by
  obtain ⟨uβ, huβ⟩ := hβ_unit
  let β : K₁ := algebraMap R₁ K₁ uβ.1
  have hβ_eq : β = algebraMap R₁ K₁ (t₁ - σR₁ c * α) := congrArg (algebraMap R₁ K₁) huβ
  have hβ_ne : β ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R₁ K₁)).mpr uβ.ne_zero
  have hσβ_ne : σQ β ≠ 0 := (map_ne_zero σQ.toRingEquiv.toRingHom).mpr hβ_ne
  let x : V₁ := u - (algebraMap R₁ K₁ c) • w
  have hx_mem : x ∈ Λ₂ := by
    change u - (algebraMap R₁ K₁ c) • w ∈ Λ₂
    rw [algebraMap_smul K₁ c w]
    exact Λ₂.sub_mem hu_mem (Λ₂.smul_mem c hw_mem)
  have hux : H₁.form u x = β := by
    change H₁.form u (u - (algebraMap R₁ K₁ c) • w) = β
    rw [map_sub, H₁.form_smul_right, hu_form, ← hα, hσ_compat, hβ_eq, map_sub, map_mul]
  have hxx : H₁.form x x = β + σQ β := by
    have hwu : H₁.form w u = σQ (H₁.form u w) := H₁.symm u w
    change H₁.form (u - (algebraMap R₁ K₁ c) • w) (u - (algebraMap R₁ K₁ c) • w) = _
    have hcc : algebraMap R₁ K₁ (σR₁ c) * (algebraMap R₁ K₁ c * algebraMap R₁ K₁ t₁) =
        algebraMap R₁ K₁ t₁ := by
      rw [← mul_assoc, ← map_mul, mul_comm (σR₁ c) c, hc_norm, map_one, one_mul]
    rw [map_sub H₁.form, LinearMap.sub_apply, map_sub, map_sub,
      H₁.form_smul_left, H₁.form_smul_right, H₁.form_smul_right, H₁.form_smul_left,
      hu_form, hw_form, hwu, ← hα, hσ_compat, hσ_compat, hcc,
      hβ_eq, map_sub, map_mul, map_sub, map_mul, hσ_compat, hσ_compat, hσ_compat, hσ_t₁, hσR_inv]
    ring
  let sFwd : V₁ →ₗ[K₁] V₁ :=
    { toFun := fun v ↦ v - (H₁.form v x / β) • x
      map_add' := fun v₁ v₂ ↦ by
        rw [map_add H₁.form, LinearMap.add_apply, add_div, add_smul]
        abel
      map_smul' := fun k v ↦ by
        rw [H₁.form_smul_left, mul_div_assoc, mul_smul, RingHom.id_apply]
        exact (smul_sub k v ((H₁.form v x / β) • x)).symm }
  let sBwd : V₁ →ₗ[K₁] V₁ :=
    { toFun := fun v ↦ v - (H₁.form v x / σQ β) • x
      map_add' := fun v₁ v₂ ↦ by
        rw [map_add H₁.form, LinearMap.add_apply, add_div, add_smul]
        abel
      map_smul' := fun k v ↦ by
        rw [H₁.form_smul_left, mul_div_assoc, mul_smul, RingHom.id_apply]
        exact (smul_sub k v ((H₁.form v x / σQ β) • x)).symm }
  let sEqv : V₁ ≃ₗ[K₁] V₁ := LinearEquiv.ofLinearMap sFwd sBwd
    (LinearMap.ext fun v ↦ by
      change (v - (H₁.form v x / σQ β) • x) -
        (H₁.form (v - (H₁.form v x / σQ β) • x) x / β) • x = v
      rw [map_sub H₁.form, LinearMap.sub_apply, H₁.form_smul_left, hxx]
      have hscal : H₁.form v x / σQ β +
          (H₁.form v x - H₁.form v x / σQ β * (β + σQ β)) / β = 0 := by
        field_simp [hβ_ne, hσβ_ne]
        ring
      rw [sub_sub, ← add_smul, hscal, zero_smul, sub_zero])
    (LinearMap.ext fun v ↦ by
      change (v - (H₁.form v x / β) • x) -
        (H₁.form (v - (H₁.form v x / β) • x) x / σQ β) • x = v
      rw [map_sub H₁.form, LinearMap.sub_apply, H₁.form_smul_left, hxx]
      have hscal : H₁.form v x / β +
          (H₁.form v x - H₁.form v x / β * (β + σQ β)) / σQ β = 0 := by
        field_simp [hβ_ne, hσβ_ne]
        ring
      rw [sub_sub, ← add_smul, hscal, zero_smul, sub_zero])
  refine ⟨sEqv, fun v₁ v₂ ↦ ?_, ?_, fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩⟩
  · have hs_aux : ∀ x₀ : V₁, H₁.form x₀ x₀ = β + σQ β →
        H₁.form (v₁ - (H₁.form v₁ x₀ / β) • x₀) (v₂ - (H₁.form v₂ x₀ / β) • x₀) =
          H₁.form v₁ v₂ :=
      fun x₀ hxx₀ ↦ by
        rw [map_sub H₁.form, LinearMap.sub_apply, map_sub (H₁.form v₁),
          map_sub (H₁.form ((H₁.form v₁ x₀ / β) • x₀)), H₁.form_smul_right, H₁.form_smul_left,
          H₁.form_smul_left, H₁.form_smul_right, H₁.symm v₂ x₀, hxx₀, map_div₀]
        field_simp [hβ_ne, hσβ_ne]
        ring
    exact hs_aux x hxx
  · change u - (H₁.form u x / β) • x = (algebraMap R₁ K₁ c) • w
    rw [hux, div_self hβ_ne, one_smul]
    dsimp only [x]
    abel
  · rw [← sEqv.symm_apply_apply v]
    obtain ⟨rv, hrv⟩ := hΛ₂_int (sEqv v) hv x hx_mem
    have hinv_σβ : algebraMap R₁ K₁ (σR₁ (↑uβ⁻¹)) * σQ β = 1 := by
      dsimp only [β]
      rw [← hσ_compat, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
    have hdiv_eq : H₁.form (sEqv v) x / σQ β = algebraMap R₁ K₁ (rv * σR₁ (↑uβ⁻¹)) := by
      rw [← hrv, map_mul, div_eq_iff hσβ_ne, mul_assoc, hinv_σβ, mul_one]
    change sEqv v - (H₁.form (sEqv v) x / σQ β) • x ∈ Λ₂
    rw [hdiv_eq, algebraMap_smul K₁]
    exact Λ₂.sub_mem hv (Λ₂.smul_mem _ hx_mem)
  · obtain ⟨rv, hrv⟩ := hΛ₂_int v hv x hx_mem
    have hinv_β : algebraMap R₁ K₁ (↑uβ⁻¹ : R₁) * β = 1 := by
      dsimp only [β]
      rw [← map_mul, Units.inv_mul, map_one]
    have hdiv_eq : H₁.form v x / β = algebraMap R₁ K₁ (rv * ↑uβ⁻¹) := by
      rw [← hrv, map_mul, div_eq_iff hβ_ne, mul_assoc, hinv_β, mul_one]
    change v - (H₁.form v x / β) • x ∈ Λ₂
    rw [hdiv_eq, algebraMap_smul K₁]
    exact Λ₂.sub_mem hv (Λ₂.smul_mem _ hx_mem)

/-- **2-Candidate Integral Jacobson Reflection & Orthogonal-Complement Transporter** at all
non-split primes `𝔭 ∉ tPrimesFinset F ht_ne` (covering ramified primes and dyadic/odd inert primes
where `t ∉ 𝔭.asIdeal`). -/
theorem exists_nonSplit_localAdicTransporter_of_notMem
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    (hndyad : ∀ 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E, (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0)
    {t : 𝓞 F} (ht_ne : t ≠ 0) (hv₀_quad : H.quadFForm v₀ = algebraMap (𝓞 F) F t)
    {M₁ M₂ : Submodule (𝓞 E) V}
    (hM₁_int : M₁ ≤ cmHermitianDual H M₁) (hv₀_M₁ : v₀ ∈ M₁)
    (hM₂_int : M₂ ≤ cmHermitianDual H M₂) (hv₀_M₂ : v₀ ∈ M₂)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hnot : 𝔭 ∉ tPrimesFinset F ht_ne)
    (hns : 𝔭 ∈ TauCeti.NumberField.ramifiedSupport F E ∨ IsInertPrime F E 𝔭)
    (htr : Nonempty (AdicTransporter H M₁ M₂ 𝔭)) :
    Nonempty (AdicTransporter (orthComplementSpace H v₀ hv₀)
      (M₁.comap ((orthComplement H v₀).subtype.restrictScalars (𝓞 E)))
      (M₂.comap ((orthComplement H v₀).subtype.restrictScalars (𝓞 E))) 𝔭) := by
  obtain ⟨⟨g₀, hg₀_lat⟩⟩ := htr
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  have hcard1 := nonSplit_card_eq_one hns
  obtain ⟨Q, hQ_under⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) 𝔭
  have : Q.asIdeal.LiesOver 𝔭.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hQ_under
  let K₁ := Q.adicCompletion E
  let R₁ := Q.adicCompletionIntegers E
  let eV := nonsplitVecEquiv (V := V) hσ hcard1 Q
  let H₁ := nonSplitSpace hσ H hcard1 Q
  let σR₁ := nonsplitInvolution σ hcard1 Q
  obtain ⟨hσQ_ne, _, _, _⟩ := nonsplitLocalAut_props hσ hcard1 Q
  obtain ⟨hσR_inv, hσ_compat, hσ_R₀, hσm⟩ := nonsplitInvolution_props hσ hcard1 Q
  obtain ⟨g₁, hg₁_def, hg₁_form⟩ := (nonSplit_unitary_iff hσ H hcard1 Q).1 g₀
  let Λ₁ := toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 M₁)
    (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 M₁ r hz)
  let Λ₂ := toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 M₂)
    (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 M₂ r hz)
  have hg₁_lat : ∀ x : K₁ ⊗[E] V, g₁ x ∈ Λ₂ ↔ x ∈ Λ₁ := fun x ↦ by
    rw [hg₁_def, mem_toNonsplitSubmodule_iff, mem_toNonsplitSubmodule_iff]
    exact ⟨fun ⟨z₂, hz₂, heq⟩ ↦ ⟨eV.symm x, (hg₀_lat _).mp (eV.injective heq ▸ hz₂),
      eV.apply_symm_apply x⟩, fun ⟨z₁, hz₁, heq⟩ ↦
        ⟨g₀.1 z₁, (hg₀_lat z₁).mpr hz₁, by
          have hx_eq : eV.symm x = z₁ := eV.injective (by rw [eV.apply_symm_apply]
                                                          exact heq.symm)
          rw [hx_eq]⟩⟩
  have hΛ₂_int : ∀ x ∈ Λ₂, ∀ y ∈ Λ₂, H₁.form x y ∈ Set.range (algebraMap R₁ K₁) := by
    have hgen : ∀ x ∈ adicBaseLattice F 𝔭 M₂, ∀ y ∈ adicBaseLattice F 𝔭 M₂,
        H₁.form (eV x) (eV y) ∈ R₁ := by
      intro x hx
      change x ∈ Submodule.span R₀ ((fun m ↦ (1 : K₀) ⊗ₜ[F] m) '' (M₂ : Set V)) at hx
      induction hx using Submodule.span_induction with
      | mem _ hu =>
        obtain ⟨u, huM, rfl⟩ := hu
        intro y hy
        change y ∈ Submodule.span R₀ ((fun m ↦ (1 : K₀) ⊗ₜ[F] m) '' (M₂ : Set V)) at hy
        induction hy using Submodule.span_induction with
        | mem _ hv =>
          obtain ⟨v, hvM, rfl⟩ := hv
          obtain ⟨r, hr⟩ := hM₂_int huM v hvM
          rw [nonsplitVecEquiv_tmul, nonsplitVecEquiv_tmul, nonSplitSpace_form_tmul, map_one,
            map_one, mul_one, one_mul, ← hr,
            HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]
          exact (algebraMap (𝓞 E) R₁ r).2
        | zero =>
          rw [map_zero, map_zero]
          exact zero_mem _
        | add _ _ _ _ h₁ h₂ =>
          rw [map_add, map_add]
          exact add_mem h₁ h₂
        | smul c₀ z₀ _ ih =>
          change H₁.form _ (eV ((c₀ : K₀) • z₀)) ∈ R₁
          have hcoe' : algebraMap K₀ K₁ (c₀ : K₀) = algebraMap R₁ K₁ (algebraMap R₀ R₁ c₀) := by
            change algebraMap K₀ K₁ (c₀ : K₀) = ((algebraMap R₀ R₁ c₀ : R₁) : K₁)
            rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
              HeightOneSpectrum.coe_adicCompletionIntegersExtension,
              HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
          rw [eV.map_smul, ← IsScalarTower.algebraMap_smul K₁ (c₀ : K₀), hcoe',
            H₁.form_smul_right, hσ_compat]
          exact mul_mem (σR₁ (algebraMap R₀ R₁ c₀)).2 ih
      | zero =>
        intro _ _
        rw [map_zero, H₁.form_zero_left]
        exact zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        intro y hy
        rw [map_add, map_add, LinearMap.add_apply]
        exact add_mem (h₁ y hy) (h₂ y hy)
      | smul c₀ z₀ _ ih =>
        intro y hy
        change H₁.form (eV ((c₀ : K₀) • z₀)) _ ∈ R₁
        have hcoe' : algebraMap K₀ K₁ (c₀ : K₀) = algebraMap R₁ K₁ (algebraMap R₀ R₁ c₀) := by
          change algebraMap K₀ K₁ (c₀ : K₀) = ((algebraMap R₀ R₁ c₀ : R₁) : K₁)
          rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
            HeightOneSpectrum.coe_adicCompletionIntegersExtension,
            HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
        rw [eV.map_smul, ← IsScalarTower.algebraMap_smul K₁ (c₀ : K₀), hcoe',
          H₁.form_smul_left]
        exact mul_mem (algebraMap R₀ R₁ c₀).2 (ih y hy)
    intro x₀ hx₀ y₀ hy₀
    obtain ⟨x, hx, rfl⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mp hx₀
    obtain ⟨y, hy, rfl⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mp hy₀
    exact ⟨⟨_, hgen x hx y hy⟩, rfl⟩
  let w : K₁ ⊗[E] V := eV ((1 : K₀) ⊗ₜ[F] v₀)
  let u : K₁ ⊗[E] V := g₁ w
  have hw_mem : w ∈ Λ₂ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mpr
    ⟨(1 : K₀) ⊗ₜ[F] v₀, Submodule.subset_span ⟨v₀, hv₀_M₂, rfl⟩, rfl⟩
  have hu_mem : u ∈ Λ₂ := (hg₁_lat w).mpr ((mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mpr
    ⟨(1 : K₀) ⊗ₜ[F] v₀, Submodule.subset_span ⟨v₀, hv₀_M₁, rfl⟩, rfl⟩)
  have ht_not : t ∉ 𝔭.asIdeal := fun hm ↦ hnot (mem_tPrimesFinset.mpr hm)
  obtain ⟨ut₀, hut₀⟩ := (𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) t).mpr ht_not
  let t₁ : R₁ := algebraMap R₀ R₁ ut₀
  have ht₁_unit : IsUnit t₁ := ut₀.isUnit.map (algebraMap R₀ R₁)
  have hσ_t₁ : σR₁ t₁ = t₁ := hσ_R₀ ut₀
  have hw_form : H₁.form w w = algebraMap R₁ K₁ t₁ := by
    rw [← H₁.algebraMap_quadFForm hσQ_ne, (nonSplitSpace_symm_and_quad hσ H hcard1 Q).2,
      QuadraticForm.baseChange_tmul, hv₀_quad, one_mul, Algebra.smul_def, mul_one]
    have hutK : algebraMap F K₀ (algebraMap (𝓞 F) F t) = ((ut₀ : R₀) : K₀) :=
      (𝔭.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers t).trans
        (congrArg Subtype.val hut₀.symm)
    rw [hutK]
    change algebraMap K₀ K₁ (ut₀ : K₀) = (algebraMap R₀ R₁ ut₀ : K₁)
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
      HeightOneSpectrum.coe_adicCompletionIntegersExtension,
      HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
  have hu_form : H₁.form u u = algebraMap R₁ K₁ t₁ := (hg₁_form w w).trans hw_form
  obtain ⟨α, hα⟩ := hΛ₂_int u hu_mem w hw_mem
  have hex_c : ∃ c : R₁, IsUnit c ∧ c * σR₁ c = 1 ∧ IsUnit (t₁ - σR₁ c * α) := by
    by_cases h1 : IsUnit (t₁ - α)
    · exact ⟨1, isUnit_one, by rw [map_one, mul_one], by simpa using h1⟩
    · have hα_unit : IsUnit α := by
        by_contra hnot_α
        have hm1 : t₁ - α ∈ IsLocalRing.maximalIdeal R₁ := (IsLocalRing.mem_maximalIdeal _).mpr h1
        have hmα : α ∈ IsLocalRing.maximalIdeal R₁ := (IsLocalRing.mem_maximalIdeal _).mpr hnot_α
        exact isUnit_iff_notMem_maximalIdeal.mp ht₁_unit
          (by simpa only [sub_add_cancel] using (IsLocalRing.maximalIdeal R₁).add_mem hm1 hmα)
      rcases hns with hram | hinert
      · have h2_not : (2 : 𝓞 F) ∉ 𝔭.asIdeal := hndyad 𝔭 hram
        have h2_unit : IsUnit (2 : R₁) := by
          have h2₀ : IsUnit (2 : R₀) := by
            simpa only [map_ofNat] using
              (𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) 2).mpr h2_not
          simpa only [map_ofNat] using h2₀.map (algebraMap R₀ R₁)
        refine ⟨-1, isUnit_one.neg, by rw [map_neg, map_one, neg_mul_neg, mul_one], ?_⟩
        rw [map_neg, map_one, neg_mul, sub_neg_eq_add]
        refine isUnit_iff_notMem_maximalIdeal.mpr fun hm2 ↦ ?_
        have hm1 : t₁ - α ∈ IsLocalRing.maximalIdeal R₁ := (IsLocalRing.mem_maximalIdeal _).mpr h1
        have hsum : (2 : R₁) * t₁ ∈ IsLocalRing.maximalIdeal R₁ := by
          simpa only [show (t₁ - α) + (t₁ + 1 * α) = (2 : R₁) * t₁ by ring] using
            (IsLocalRing.maximalIdeal R₁).add_mem hm1 hm2
        exact isUnit_iff_notMem_maximalIdeal.mp (h2_unit.mul ht₁_unit) hsum
      · obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible R₀
        have : Finite (IsLocalRing.ResidueField R₁) :=
          have : Finite (𝓞 E ⧸ Q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
          Finite.of_equiv _ (Q.residueFieldEquivAdicCompletionIntegers (K := E)).toEquiv
        obtain ⟨_, _, hquad_res, _, _⟩ := inert_local_ring_props hσ hinert Q hπ₀
        obtain ⟨zbar, hzbar_norm, hzbar_ne⟩ := hquad_res.exists_relNorm_eq_one_and_map_ne_self
        obtain ⟨z₀, rfl⟩ := Ideal.Quotient.mk_surjective zbar
        have hz_sub_nmem : σR₁ z₀ - z₀ ∉ IsLocalRing.maximalIdeal R₁ := fun hm ↦ hzbar_ne <| by
          change inertResidueInvolution σR₁ hσm (IsLocalRing.residue R₁ z₀) =
            IsLocalRing.residue R₁ z₀
          rw [inertResidueInvolution_residue]
          exact Ideal.Quotient.eq.mpr hm
        have hz₀_unit : IsUnit z₀ := by
          by_contra hnz
          have hm : z₀ ∈ IsLocalRing.maximalIdeal R₁ := (IsLocalRing.mem_maximalIdeal _).mpr hnz
          exact hz_sub_nmem ((IsLocalRing.maximalIdeal R₁).sub_mem (hσm z₀ hm) hm)
        obtain ⟨uz, rfl⟩ := hz₀_unit
        let c : R₁ := uz.1 * σR₁ (↑uz⁻¹)
        have hc_unit : IsUnit c := uz.isUnit.mul ((↑uz⁻¹ : R₁ˣ).isUnit.map σR₁)
        have hc_norm : c * σR₁ c = 1 := by
          dsimp only [c]
          rw [map_mul, hσR_inv]
          calc uz.1 * σR₁ (↑uz⁻¹) * (σR₁ uz.1 * ↑uz⁻¹)
              = (uz.1 * ↑uz⁻¹) * σR₁ (uz.1 * ↑uz⁻¹) := by
                rw [map_mul]
                ring
            _ = 1 := by rw [Units.mul_inv, map_one, mul_one]
        have hσc_sub_unit : IsUnit (σR₁ c - 1) := by
          have hprod : (σR₁ c - 1) * uz.1 = σR₁ uz.1 - uz.1 := by
            dsimp only [c]
            rw [map_mul, hσR_inv]
            calc (σR₁ uz.1 * ↑uz⁻¹ - 1) * uz.1
                = σR₁ uz.1 * (↑uz⁻¹ * uz.1) - uz.1 := by ring
              _ = σR₁ uz.1 - uz.1 := by rw [Units.inv_mul, mul_one]
          have hprod_unit : IsUnit ((σR₁ c - 1) * uz.1) :=
            isUnit_iff_notMem_maximalIdeal.mpr (hprod.symm ▸ hz_sub_nmem)
          exact isUnit_of_mul_isUnit_left hprod_unit
        refine ⟨c, hc_unit, hc_norm,
          isUnit_iff_notMem_maximalIdeal.mpr fun hm2 ↦ ?_⟩
        have hm1 : t₁ - α ∈ IsLocalRing.maximalIdeal R₁ := (IsLocalRing.mem_maximalIdeal _).mpr h1
        have hdiff : (σR₁ c - 1) * α ∈ IsLocalRing.maximalIdeal R₁ := by
          simpa only [show (t₁ - α) - (t₁ - σR₁ c * α) = (σR₁ c - 1) * α by ring] using
            (IsLocalRing.maximalIdeal R₁).sub_mem hm1 hm2
        exact isUnit_iff_notMem_maximalIdeal.mp (hσc_sub_unit.mul hα_unit) hdiff
  obtain ⟨c, hc_unit, hc_norm, hβ_unit⟩ := hex_c
  obtain ⟨sEqv, hs_form, hs_u, hs_lat⟩ := exists_jacobson_reflection hσR_inv hσ_compat H₁ hΛ₂_int
    hu_mem hw_mem hσ_t₁ hw_form hu_form hα hc_norm hβ_unit
  let h₁ : (K₁ ⊗[E] V) ≃ₗ[K₁] (K₁ ⊗[E] V) := g₁.trans sEqv
  obtain ⟨gTot, hgTot_eq⟩ := (nonSplit_unitary_iff hσ H hcard1 Q).2 h₁
    (fun v₁ v₂ ↦ (hs_form (g₁ v₁) (g₁ v₂)).trans (hg₁_form v₁ v₂))
  have hgTot_lat : ∀ z : K₀ ⊗[F] V,
      gTot.1 z ∈ adicBaseLattice F 𝔭 M₂ ↔ z ∈ adicBaseLattice F 𝔭 M₁ := fun z ↦ by
    have hmem_iff : ∀ (M : Submodule (𝓞 E) V) (z₀ : K₀ ⊗[F] V),
        z₀ ∈ adicBaseLattice F 𝔭 M ↔ eV z₀ ∈ toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 M)
          (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 M r hz) :=
      fun M z₀ ↦ by
        rw [mem_toNonsplitSubmodule_iff]
        exact ⟨fun hz ↦ ⟨z₀, hz, rfl⟩, fun ⟨z', hz', heq⟩ ↦ eV.injective heq ▸ hz'⟩
    rw [hmem_iff M₂, hmem_iff M₁, hgTot_eq]
    exact (hs_lat (g₁ (eV z))).trans (hg₁_lat (eV z))
  let ι := orthInclAdic H v₀ 𝔭
  let pr := orthProjAdic H v₀ hv₀ 𝔭
  have hcK₁_ne : algebraMap R₁ K₁ c ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R₁ K₁)).mpr hc_unit.ne_zero
  have hh₁_w : h₁ w = (algebraMap R₁ K₁ c) • w := hs_u
  have hh₁_symm_w : h₁.symm w = ((algebraMap R₁ K₁ c)⁻¹) • w := by
    apply h₁.injective
    rw [h₁.apply_symm_apply, h₁.map_smul, hh₁_w, smul_smul, inv_mul_cancel₀ hcK₁_ne, one_smul]
  have hfwd_ι : ∀ y : K₀ ⊗[F] orthComplement H v₀, gTot.1 (ι y) = ι (pr (gTot.1 (ι y))) :=
    fun y ↦ by
      obtain ⟨y', hy'⟩ := nonSplit_orth_invariant hσ H hv₀ hcard1 Q h₁
        (fun v₁ v₂ ↦ (hs_form (g₁ v₁) (g₁ v₂)).trans (hg₁_form v₁ v₂)) hcK₁_ne hh₁_w y
      have hge : gTot.1 (ι y) = eV.symm (h₁ (eV (ι y))) :=
        eV.injective (by rw [hgTot_eq, eV.apply_symm_apply])
      rw [hge, hy', orthProjAdic_comp_orthInclAdic]
  have hbwd_ι : ∀ y : K₀ ⊗[F] orthComplement H v₀,
      gTot.1.symm (ι y) = ι (pr (gTot.1.symm (ι y))) := fun y ↦ by
    obtain ⟨y', hy'⟩ := nonSplit_orth_invariant hσ H hv₀ hcard1 Q h₁.symm
      (fun v₁ v₂ ↦ by
        have := (hs_form (g₁ (h₁.symm v₁)) (g₁ (h₁.symm v₂))).trans
          (hg₁_form (h₁.symm v₁) (h₁.symm v₂))
        change H₁.form (h₁ (h₁.symm v₁)) (h₁ (h₁.symm v₂)) =
          H₁.form (h₁.symm v₁) (h₁.symm v₂) at this
        rw [h₁.apply_symm_apply, h₁.apply_symm_apply] at this
        exact this.symm)
      (inv_ne_zero hcK₁_ne) hh₁_symm_w y
    have hge : gTot.1.symm (ι y) = eV.symm (h₁.symm (eV (ι y))) := by
      apply gTot.1.injective
      apply eV.injective
      rw [gTot.1.apply_symm_apply, hgTot_eq, eV.apply_symm_apply, h₁.apply_symm_apply]
    rw [hge, hy', orthProjAdic_comp_orthInclAdic]
  let ψEqv : (K₀ ⊗[F] orthComplement H v₀) ≃ₗ[K₀] (K₀ ⊗[F] orthComplement H v₀) :=
    LinearEquiv.ofLinearMap (pr.comp (gTot.1.toLinearMap.comp ι))
      (pr.comp (gTot.1.symm.toLinearMap.comp ι))
      (LinearMap.ext fun y ↦ by
        change pr (gTot.1 (ι (pr (gTot.1.symm (ι y))))) = y
        rw [← hbwd_ι y, gTot.1.apply_symm_apply, orthProjAdic_comp_orthInclAdic])
      (LinearMap.ext fun y ↦ by
        change pr (gTot.1.symm (ι (pr (gTot.1 (ι y))))) = y
        rw [← hfwd_ι y, gTot.1.symm_apply_apply, orthProjAdic_comp_orthInclAdic])
  have hψ_ι : ∀ y : K₀ ⊗[F] orthComplement H v₀, ι (ψEqv y) = gTot.1 (ι y) :=
    fun y ↦ (hfwd_ι y).symm
  obtain ⟨hgTot_comm, hgTot_quad⟩ := mem_localAdicUnitary_iff.mp gTot.2
  have hψ_unit : ψEqv ∈ localAdicUnitary (orthComplementSpace H v₀ hv₀) 𝔭 := by
    refine mem_localAdicUnitary_iff.mpr ⟨fun a ↦ LinearMap.ext fun y ↦ ?_, fun y ↦ ?_⟩
    · have hι_inj : Function.Injective ι := fun y₁ y₂ h ↦ by
        rw [← orthProjAdic_comp_orthInclAdic H v₀ hv₀ 𝔭 y₁,
          ← orthProjAdic_comp_orthInclAdic H v₀ hv₀ 𝔭 y₂, h]
      apply hι_inj
      have hι_comm : ∀ (b : E) (u : K₀ ⊗[F] orthComplement H v₀),
          ι ((((LinearMap.lsmul E (orthComplement H v₀) b).restrictScalars F).baseChange K₀) u) =
            (((LinearMap.lsmul E V b).restrictScalars F).baseChange K₀) (ι u) := fun b u ↦ by
        induction u using TensorProduct.inductionOn with
        | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
        | tmul c₀ u₀ =>
          dsimp only [ι]
          change orthInclAdic H v₀ 𝔭 (c₀ ⊗ₜ[F] (b • u₀)) =
            (((LinearMap.lsmul E V b).restrictScalars F).baseChange K₀)
              (orthInclAdic H v₀ 𝔭 (c₀ ⊗ₜ[F] u₀))
          rw [orthInclAdic_tmul, orthInclAdic_tmul, LinearMap.baseChange_tmul]
          rfl
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hψ_ι, hι_comm, hι_comm, hψ_ι]
      exact LinearMap.congr_fun (hgTot_comm a) (ι y)
    · have hsymm_ι : ∀ u₁ u₂ : K₀ ⊗[F] orthComplement H v₀,
          (orthComplementSpace H v₀ hv₀).symmFForm.baseChange K₀ u₁ u₂ =
            H.symmFForm.baseChange K₀ (ι u₁) (ι u₂) := by
        intro u₁
        induction u₁ using TensorProduct.inductionOn with
        | add a₁ a₂ iha₁ iha₂ =>
          intro u₂
          rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply,
            iha₁ u₂, iha₂ u₂]
        | tmul c₁ x₁ =>
          intro u₂
          induction u₂ using TensorProduct.inductionOn with
          | add b₁ b₂ ihb₁ ihb₂ =>
            rw [map_add, map_add, map_add, ihb₁, ihb₂]
          | tmul c₂ x₂ =>
            dsimp only [ι]
            rw [orthInclAdic_tmul, orthInclAdic_tmul,
              LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
              CMHermitianSpace.symmFForm_apply, CMHermitianSpace.symmFForm_apply,
              orthComplementSpace_form_apply]
      have hcomp_q : ∀ u : K₀ ⊗[F] orthComplement H v₀,
          (orthComplementSpace H v₀ hv₀).quadFForm.baseChange K₀ u =
            H.quadFForm.baseChange K₀ (ι u) := fun u ↦ by
        induction u using TensorProduct.inductionOn with
        | add u₁ u₂ ih₁ ih₂ =>
          have hp₁ := polar_quadFForm_baseChange hσ (orthComplementSpace H v₀ hv₀) (A := K₀) u₁ u₂
          have hp₂ := polar_quadFForm_baseChange hσ H (A := K₀) (ι u₁) (ι u₂)
          rw [QuadraticMap.polar, ih₁, ih₂, hsymm_ι u₁ u₂] at hp₁
          rw [QuadraticMap.polar, ← map_add ι] at hp₂
          linear_combination hp₁ - hp₂
        | tmul c₀ u₀ =>
          dsimp only [ι]
          rw [orthInclAdic_tmul, QuadraticForm.baseChange_tmul,
            QuadraticForm.baseChange_tmul, CMHermitianSpace.quadFForm_apply,
            CMHermitianSpace.quadFForm_apply, orthComplementSpace_form_apply]
      rw [hcomp_q, hcomp_q, hψ_ι, hgTot_quad]
  obtain ⟨hM₁_comap, _, _, _, _⟩ :=
    adicBaseLattice_orthSplit_of_notMem hσ H hv₀ ht_ne hv₀_quad hM₁_int hv₀_M₁ hnot
  obtain ⟨hM₂_comap, _, _, _, _⟩ :=
    adicBaseLattice_orthSplit_of_notMem hσ H hv₀ ht_ne hv₀_quad hM₂_int hv₀_M₂ hnot
  refine ⟨⟨⟨ψEqv, hψ_unit⟩, fun y ↦ ?_⟩⟩
  rw [← hM₁_comap, ← hM₂_comap]
  change ι (ψEqv y) ∈ adicBaseLattice F 𝔭 M₂ ↔ ι y ∈ adicBaseLattice F 𝔭 M₁
  rw [hψ_ι]
  exact hgTot_lat (ι y)

/-- **Odd Inert Local Unitary Transitivity on `T'`-Quasi-Self-Dual Lattices**: at any odd inert
prime `𝔭`, any two full `T'`-quasi-self-dual lattices `N₁, N₂` in a Hermitian space `(W₀, HW)` of
rank `d ≥ 1` are locally isometric (`Nonempty (AdicTransporter HW N₁ N₂ 𝔭)`). -/
theorem exists_oddInert_localAdicUnitary_of_qsd
    {F E W₀ : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup W₀] [Module E W₀] [FiniteDimensional E W₀] [Module F W₀] [IsScalarTower F E W₀]
    [Module (𝓞 E) W₀] [IsScalarTower (𝓞 E) E W₀]
    (HW : CMHermitianSpace F E σ W₀) {d : ℕ} (hd1 : 1 ≤ d) (hd : Module.finrank E W₀ = d)
    {T' : Finset (HeightOneSpectrum (𝓞 F))}
    {N₁ N₂ : Submodule (𝓞 E) W₀} (hN₁_full : IsFullOELattice (E := E) N₁)
    (hN₁_qsd : IsQuasiUnimodular HW T' N₁)
    (hN₂_full : IsFullOELattice (E := E) N₂)
    (hN₂_qsd : IsQuasiUnimodular HW T' N₂)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h2_not : (2 : 𝓞 F) ∉ 𝔭.asIdeal)
    (hinert : IsInertPrime F E 𝔭) :
    Nonempty (AdicTransporter HW N₁ N₂ 𝔭) := by
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  have hcard1 := ((isInertPrime_def F E 𝔭).mp hinert).2
  obtain ⟨Q, hQ_under⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) 𝔭
  have : Q.asIdeal.LiesOver 𝔭.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hQ_under
  let K₁ := Q.adicCompletion E
  let R₁ := Q.adicCompletionIntegers E
  let eW := nonsplitVecEquiv (V := W₀) hσ hcard1 Q
  let HW₁ := nonSplitSpace hσ HW hcard1 Q
  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible R₀
  have : Finite (IsLocalRing.ResidueField R₁) :=
    have : Finite (𝓞 E ⧸ Q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
    Finite.of_equiv _ (Q.residueFieldEquivAdicCompletionIntegers (K := E)).toEquiv
  obtain ⟨hfix, hπ₁_irr, hquad_res, _, hnorm_surj⟩ := inert_local_ring_props hσ hinert Q hπ₀
  obtain ⟨hσR_inv, hσ_compat, _, hσm⟩ := nonsplitInvolution_props hσ hcard1 Q
  have h2_unit : IsUnit (2 : R₀) := by
    simpa only [map_ofNat] using
      (𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) 2).mpr h2_not
  let Λ₁ := toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 N₁)
    (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 N₁ r hz)
  let Λ₂ := toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 N₂)
    (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 N₂ r hz)
  have hrank₁ : Module.finrank K₁ (K₁ ⊗[E] W₀) = d := by rw [Module.finrank_baseChange, hd]
  have hdual_eq : ∀ (N : Submodule (𝓞 E) W₀), IsFullOELattice (E := E) N →
      inertDual HW₁ (toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 N)
        (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 N r hz)) =
      toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 (cmHermitianDual HW N))
        (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 (cmHermitianDual HW N) r hz) :=
    fun N hN ↦ by
      rw [← inert_unramified_dual_eq hσ HW hinert Q
        (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 N r hz)]
      have heq_loc := (adicBaseLattice_cmHermitianDual_eq HW hN 𝔭).symm
      ext x
      simp only [mem_toNonsplitSubmodule_iff, Set.mem_image, heq_loc]
  have hex_bases : ∃ (b₁ : Module.Basis (Fin d) R₁ Λ₁) (b₂ : Module.Basis (Fin d) R₁ Λ₂),
      ∀ i j : Fin d, HW₁.form (b₁ i).1 (b₁ j).1 = HW₁.form (b₂ i).1 (b₂ j).1 := by
    by_cases hmT : 𝔭 ∈ T'
    · have halmost : ∀ (N : Submodule (𝓞 E) W₀), IsFullOELattice (E := E) N →
          IsQuasiUnimodular HW T' N →
          IsAlmostUnimodular HW₁ (algebraMap R₀ R₁ π₀)
            (toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 N)
              (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 N r hz)) := fun N hN hq ↦ by
        obtain ⟨hint, _, hT_prop⟩ := (isQuasiUnimodular_def HW T' N).mp hq
        obtain ⟨hsmul, hcard⟩ := hT_prop 𝔭 hmT
        let M_ns := toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 N)
          (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 N r hz)
        refine ⟨isFullLocal_toNonsplit_adicBaseLattice hσ hcard1 Q hN, ?_, ?_, ?_⟩
        · rw [hdual_eq N hN]
          intro x hx
          obtain ⟨z, hz, rfl⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mp hx
          exact (mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mpr
            ⟨z, (le_iff_forall_adicBaseLattice_le (F := F) (E := E) N _).mp hint 𝔭 hz, rfl⟩
        · rw [hdual_eq N hN]
          intro x hx
          obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
          obtain ⟨z, hz, rfl⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mp hy
          rw [𝔭.map_asIdeal_adicCompletionIntegers, hπ₀.maximalIdeal_eq] at hsmul
          have hz' : π₀ • z ∈ adicBaseLattice F 𝔭 N :=
            hsmul (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self π₀) hz)
          refine (mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mpr ⟨π₀ • z, hz', ?_⟩
          change eW ((π₀ : K₀) • z) = ((algebraMap R₀ R₁ π₀ : R₁) : K₁) • eW z
          rw [eW.map_smul, ← IsScalarTower.algebraMap_smul K₁ (π₀ : K₀),
            HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
            HeightOneSpectrum.coe_adicCompletionIntegersExtension,
            HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
        · have hcard_res :
              Nat.card (IsLocalRing.ResidueField R₁) = (Ideal.absNorm 𝔭.asIdeal) ^ 2 := by
            let _ : Field (𝓞 F ⧸ 𝔭.asIdeal) := Ideal.Quotient.field 𝔭.asIdeal
            have _ : Q.asIdeal.IsMaximal := Q.isMaximal
            have : Finite (𝓞 F ⧸ 𝔭.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔭.ne_bot
            have : Finite (𝓞 E ⧸ Q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
            have : FiniteDimensional (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 E ⧸ Q.asIdeal) :=
              Module.Finite.of_finite
            change Nat.card (R₁ ⧸ IsLocalRing.maximalIdeal R₁) = _
            rw [← Nat.card_congr (Q.residueFieldEquivAdicCompletionIntegers (K := E)).toEquiv,
              Module.natCard_eq_pow_finrank (K := 𝓞 F ⧸ 𝔭.asIdeal) (V := 𝓞 E ⧸ Q.asIdeal),
              ← Ideal.inertiaDeg_eq_of_isMaximal 𝔭.asIdeal Q.asIdeal,
              (inert_ramification_and_inertiaDeg hinert Q.asIdeal).2, Ideal.absNorm_eq_natCard]
          rw [hcard_res, ← hcard, hdual_eq N hN]
          let D_loc := adicBaseLattice F 𝔭 (cmHermitianDual HW N)
          let D_ns := toNonsplitSubmodule hσ hcard1 Q D_loc
            (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 (cmHermitianDual HW N) r hz)
          let eD : ↥D_loc ≃+ ↥D_ns :=
            { toFun := fun z ↦ ⟨eW z.1,
                (mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mpr ⟨z.1, z.2, rfl⟩⟩
              invFun := fun x ↦ ⟨eW.symm x.1, by
                obtain ⟨z', hz', heq⟩ := (mem_toNonsplitSubmodule_iff hσ hcard1 Q _).mp x.2
                exact eW.injective (heq.trans (eW.apply_symm_apply x.1).symm) ▸ hz'⟩
              left_inv := fun z ↦ Subtype.ext (eW.symm_apply_apply z.1)
              right_inv := fun x ↦ Subtype.ext (eW.apply_symm_apply x.1)
              map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add eW z₁.1 z₂.1) }
          let qEqv : (↥D_loc ⧸ (adicBaseLattice F 𝔭 N).comap D_loc.subtype) ≃
              (↥D_ns ⧸ M_ns.comap D_ns.subtype) :=
            Quotient.congr eD.toEquiv fun z₁ z₂ ↦ by
              rw [Submodule.quotientRel_def, Submodule.quotientRel_def]
              change z₁.1 - z₂.1 ∈ adicBaseLattice F 𝔭 N ↔ eW z₁.1 - eW z₂.1 ∈ M_ns
              rw [← map_sub eW]
              rw [mem_toNonsplitSubmodule_iff]
              exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨w, hw, heq⟩ ↦ eW.injective heq ▸ hw⟩
          exact (Nat.card_congr qEqv).symm
      obtain ⟨b₁, hb₁⟩ := inert_almostSelfDual_basis hσR_inv hσ_compat hfix hπ₀ hπ₁_irr hσm
        hquad_res h2_unit hnorm_surj hd1 HW₁ hrank₁ (halmost N₁ hN₁_full hN₁_qsd)
      obtain ⟨b₂, hb₂⟩ := inert_almostSelfDual_basis hσR_inv hσ_compat hfix hπ₀ hπ₁_irr hσm
        hquad_res h2_unit hnorm_surj hd1 HW₁ hrank₁ (halmost N₂ hN₂_full hN₂_qsd)
      exact ⟨b₁, b₂, fun i j ↦ (hb₁ i j).trans (hb₂ i j).symm⟩
    · have hsd : ∀ (N : Submodule (𝓞 E) W₀), IsFullOELattice (E := E) N →
          IsQuasiUnimodular HW T' N →
          IsInertUnimodular HW₁ (toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 N)
            (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 N r hz)) := fun N hN hq ↦ by
        refine ⟨isFullLocal_toNonsplit_adicBaseLattice hσ hcard1 Q hN, ?_⟩
        rw [hdual_eq N hN]
        have heq := ((isQuasiUnimodular_def HW T' N).mp hq).2.1 𝔭 hmT
        ext x
        simp only [mem_toNonsplitSubmodule_iff, Set.mem_image, heq]
      obtain ⟨b₁, hb₁⟩ := inert_selfDual_basis hσR_inv hσ_compat hfix hπ₀ hπ₁_irr hσm
        hquad_res h2_unit hnorm_surj d HW₁ hrank₁ (hsd N₁ hN₁_full hN₁_qsd)
      obtain ⟨b₂, hb₂⟩ := inert_selfDual_basis hσR_inv hσ_compat hfix hπ₀ hπ₁_irr hσm
        hquad_res h2_unit hnorm_surj d HW₁ hrank₁ (hsd N₂ hN₂_full hN₂_qsd)
      exact ⟨b₁, b₂, fun i j ↦ (hb₁ i j).trans (hb₂ i j).symm⟩
  obtain ⟨b₁, b₂, hb_gram⟩ := hex_bases
  have mkBasisK₁ : ∀ {Λ : Submodule R₁ (K₁ ⊗[E] W₀)}, IsFullLocal K₁ Λ →
      ∀ b : Module.Basis (Fin d) R₁ Λ,
      ∃ bK : Module.Basis (Fin d) K₁ (K₁ ⊗[E] W₀), ∀ i : Fin d, bK i = (b i).1 := by
    intro Λ _ b
    have hli : LinearIndependent K₁ (fun i : Fin d ↦ (b i).1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      choose num den hden hfrac using fun i : Fin d ↦ IsFractionRing.div_surjective (A := R₁) (c i)
      let D : R₁ := ∏ i : Fin d, den i
      have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
        mem_nonZeroDivisors_iff_ne_zero.mp (hden i)
      have hDK_ne : algebraMap R₁ K₁ D ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R₁ K₁)).mpr hD_ne
      have hDc : ∀ i : Fin d, ∃ r : R₁, algebraMap R₁ K₁ r = algebraMap R₁ K₁ D * c i := fun i ↦ by
        obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j : Fin d ↦ den j) (Finset.mem_univ i)
        refine ⟨q * num i, ?_⟩
        have hden_ne : algebraMap R₁ K₁ (den i) ≠ 0 :=
          (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R₁ K₁)).mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp (hden i))
        have hDeq : D = den i * q := by
          change ∏ j, den j = den i * q
          rw [hq, mul_comm]
        rw [map_mul, ← hfrac i, hDeq, map_mul]
        field_simp [hden_ne]
      choose r hr using hDc
      have hsum_R₁ : ∑ i : Fin d, r i • b i = 0 := Subtype.ext <| by
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        have hmul := congrArg ((algebraMap R₁ K₁ D) • ·) hc
        rw [smul_zero, Finset.smul_sum] at hmul
        rw [← hmul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K₁ (r i), hr i, mul_smul]
      intro i
      have hri0 : r i = 0 :=
        congrFun (b.equivFun.symm.injective
          ((b.equivFun_symm_apply r).trans (hsum_R₁.trans b.equivFun.symm.map_zero.symm))) i
      have h0 : algebraMap R₁ K₁ D * c i = 0 := by rw [← hr i, hri0, map_zero]
      exact (mul_eq_zero.mp h0).resolve_left hDK_ne
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have hcard_eq : Fintype.card (Fin d) = Module.finrank K₁ (K₁ ⊗[E] W₀) := by
      rw [Fintype.card_fin, hrank₁]
    let bK := basisOfLinearIndependentOfCardEqFinrank hli hcard_eq
    exact ⟨bK, fun i ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard_eq) i⟩
  obtain ⟨bK₁, hbK₁⟩ := mkBasisK₁
    (isFullLocal_toNonsplit_adicBaseLattice hσ hcard1 Q hN₁_full) b₁
  obtain ⟨bK₂, hbK₂⟩ := mkBasisK₁
    (isFullLocal_toNonsplit_adicBaseLattice hσ hcard1 Q hN₂_full) b₂
  let g₁ : (K₁ ⊗[E] W₀) ≃ₗ[K₁] (K₁ ⊗[E] W₀) := bK₁.equiv bK₂ (Equiv.refl (Fin d))
  have hg₁_b : ∀ i : Fin d, g₁ (b₁ i).1 = (b₂ i).1 := fun i ↦ by
    rw [← hbK₁ i, ← hbK₂ i]
    exact bK₁.equiv_apply i bK₂ (Equiv.refl _)
  have hg₁_form : ∀ x y : K₁ ⊗[E] W₀, HW₁.form (g₁ x) (g₁ y) = HW₁.form x y := fun x y ↦ by
    conv_lhs => rw [← bK₁.sum_repr x, ← bK₁.sum_repr y]
    conv_rhs => rw [← bK₁.sum_repr x, ← bK₁.sum_repr y]
    rw [map_sum g₁, map_sum g₁, map_sum HW₁.form, map_sum HW₁.form,
      LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [g₁.map_smul, g₁.map_smul, hbK₁ i, hbK₁ j, hg₁_b i, hg₁_b j,
      HW₁.form_smul_left, HW₁.form_smul_right, HW₁.form_smul_left, HW₁.form_smul_right, hb_gram i j]
  have hg₁_map : ∀ {A B : Submodule R₁ (K₁ ⊗[E] W₀)} (bA : Module.Basis (Fin d) R₁ A)
      (bB : Module.Basis (Fin d) R₁ B) (f : (K₁ ⊗[E] W₀) ≃ₗ[K₁] (K₁ ⊗[E] W₀)),
      (∀ i, f (bA i).1 = (bB i).1) → ∀ x ∈ A, f x ∈ B := by
    intro A B bA bB f hf x hx
    have hrepr : ∑ i : Fin d, (bA.repr ⟨x, hx⟩ i • bA i).1 = x := by
      simpa only [Submodule.coe_sum] using congrArg Subtype.val (bA.sum_repr ⟨x, hx⟩)
    rw [← hrepr, map_sum]
    refine B.sum_mem fun i _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K₁ (bA.repr ⟨x, hx⟩ i), f.map_smul, hf i,
      algebraMap_smul K₁]
    exact B.smul_mem _ (bB i).2
  have hg₁_lat : ∀ x : K₁ ⊗[E] W₀, g₁ x ∈ Λ₂ ↔ x ∈ Λ₁ := fun x ↦
    ⟨fun hgx ↦ by
      have := hg₁_map b₂ b₁ g₁.symm (fun i ↦ g₁.symm_apply_eq.mpr (hg₁_b i).symm) (g₁ x) hgx
      rwa [g₁.symm_apply_apply] at this,
      hg₁_map b₁ b₂ g₁ hg₁_b x⟩
  obtain ⟨g₀, hg₀_eq⟩ := (nonSplit_unitary_iff hσ HW hcard1 Q).2 g₁ hg₁_form
  refine ⟨⟨g₀, fun z ↦ ?_⟩⟩
  have hmem_iff : ∀ (N : Submodule (𝓞 E) W₀) (z₀ : K₀ ⊗[F] W₀),
      z₀ ∈ adicBaseLattice F 𝔭 N ↔ eW z₀ ∈ toNonsplitSubmodule hσ hcard1 Q (adicBaseLattice F 𝔭 N)
        (fun r _ hz ↦ adicBaseLattice_oe_stable 𝔭 N r hz) :=
    fun N z₀ ↦ by
      rw [mem_toNonsplitSubmodule_iff]
      exact ⟨fun hz ↦ ⟨z₀, hz, rfl⟩, fun ⟨z', hz', heq⟩ ↦ eW.injective heq ▸ hz'⟩
  rw [hmem_iff N₂, hmem_iff N₁, hg₀_eq]
  exact hg₁_lat (eW z)

end NonSplitWittTransporters

/-! ### 2. Adic Commensurability and Inert Orthogonal Projection -/

section InertProjectionLattice

/-- Any `𝓞 E`-stable, finitely generated `R_𝔭`-submodule `Λ ⊆ F_𝔭 ⊗[F] U` spanning `F_𝔭 ⊗[F] U`
over `F_𝔭` satisfies the two-sided `(𝓞 F)⁰`-commensurability bounds relative to any full
`𝓞 E`-lattice `L₀ ⊆ U`. -/
theorem commensurable_of_full_local_submodule {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [AddCommGroup U] [Module E U] [Module F U] [IsScalarTower F E U]
    [Module (𝓞 E) U] [IsScalarTower (𝓞 E) E U]
    {L₀ : Submodule (𝓞 E) U} (hfull : IsFullOELattice (E := E) L₀)
    (𝔭 : HeightOneSpectrum (𝓞 F))
    {Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] U)}
    (hOE : ∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] U), z ∈ Λ →
      (((LinearMap.lsmul E U (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) z ∈ Λ)
    (hspan : Submodule.span (𝔭.adicCompletion F) (Λ : Set (𝔭.adicCompletion F ⊗[F] U)) = ⊤)
    (hfin : Module.Finite (𝔭.adicCompletionIntegers F) Λ) :
    (∃ c₁ : (𝓞 F)⁰, ∀ u ∈ L₀,
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (algebraMap (𝓞 F) F c₁.1 • u) ∈ Λ) ∧
    (∃ c₂ : (𝓞 F)⁰, ∀ z ∈ Λ,
      algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F c₂.1) • z ∈
        adicBaseLattice F 𝔭 L₀) := by
  let K₀ := 𝔭.adicCompletion F
  let R₀ := 𝔭.adicCompletionIntegers F
  obtain ⟨π₀, hπ₀_mem, hπ₀_ne⟩ := (Submodule.ne_bot_iff 𝔭.asIdeal).mp 𝔭.ne_bot
  obtain ⟨π_loc, hπ_loc⟩ := IsDiscreteValuationRing.exists_irreducible R₀
  let r₀ : R₀ := algebraMap (𝓞 F) R₀ π₀
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hπ₀_ne <|
    FaithfulSMul.algebraMap_injective (𝓞 F) F <| (algebraMap F K₀).injective <| by
      rw [map_zero, map_zero,
        𝔭.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers π₀]
      exact congrArg Subtype.val h0
  have hr₀_nunit : ¬ IsUnit r₀ :=
    fun hu ↦ ((𝔭.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) π₀).mp hu) hπ₀_mem
  obtain ⟨m_r, u_r, hu_r⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr₀_ne hπ_loc
  have hm_r_pos : 1 ≤ m_r := by
    rcases eq_or_ne m_r 0 with rfl | hne
    · rw [pow_zero, mul_one] at hu_r
      exact False.elim (hr₀_nunit (hu_r ▸ u_r.isUnit))
    · omega
  have hclear : ∀ c : K₀, ∃ k : ℕ, (r₀ : K₀) ^ k * c ∈ R₀ := fun c ↦ by
    obtain ⟨a, b, hb, hc_eq⟩ := IsFractionRing.div_surjective (A := R₀) c
    have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    obtain ⟨k, u_b, hu_b⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb_ne hπ_loc
    refine ⟨k, ?_⟩
    have hdvd : b ∣ r₀ ^ k := by
      rw [hu_r, hu_b, mul_pow, ← pow_mul]
      refine ⟨u_r.1 ^ k * ↑u_b⁻¹ * π_loc ^ (m_r * k - k), ?_⟩
      symm
      calc (u_b : R₀) * π_loc ^ k * (u_r.1 ^ k * ↑u_b⁻¹ * π_loc ^ (m_r * k - k))
          = ((u_b : R₀) * ↑u_b⁻¹) * u_r.1 ^ k * (π_loc ^ k * π_loc ^ (m_r * k - k)) := by ring
        _ = u_r.1 ^ k * π_loc ^ (m_r * k) := by
            rw [Units.mul_inv, one_mul, ← pow_add,
              Nat.add_sub_of_le (Nat.le_mul_of_pos_left k hm_r_pos)]
    obtain ⟨q, hq⟩ := hdvd
    have hbK_ne : (b : K₀) ≠ 0 := fun h0 ↦ hb_ne (Subtype.ext h0)
    have hval : (r₀ : K₀) ^ k * c = ((q * a : R₀) : K₀) := by
      rw [← hc_eq]
      change (r₀ : K₀) ^ k * ((a : K₀) / (b : K₀)) = (q : K₀) * (a : K₀)
      have hqK : (r₀ : K₀) ^ k = (b : K₀) * (q : K₀) := by
        simpa only [SubmonoidClass.coe_pow, MulMemClass.coe_mul] using congrArg Subtype.val hq
      rw [hqK]
      field_simp [hbK_ne]
    rw [hval]
    exact (q * a).2
  have hpow_coe : ∀ k : ℕ, algebraMap F K₀ (algebraMap (𝓞 F) F (π₀ ^ k)) = (r₀ : K₀) ^ k :=
    fun k ↦ by
      rw [map_pow, map_pow,
        HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]
      rfl
  have hpow_span : ∀ {B : Submodule R₀ (K₀ ⊗[F] U)},
      Submodule.span K₀ (B : Set (K₀ ⊗[F] U)) = ⊤ →
      ∀ z : K₀ ⊗[F] U, ∃ k : ℕ, ((r₀ : K₀) ^ k) • z ∈ B := by
    intro B hB_top z
    have hz_sp : z ∈ Submodule.span K₀ (B : Set (K₀ ⊗[F] U)) := hB_top ▸ Submodule.mem_top
    have hsmul_more : ∀ (j : ℕ) {w : K₀ ⊗[F] U}, w ∈ B → ((r₀ : K₀) ^ j) • w ∈ B :=
      fun j {w} hw ↦ by
        change ((r₀ ^ j : R₀) : K₀) • w ∈ B
        exact B.smul_mem (r₀ ^ j) hw
    induction hz_sp using Submodule.span_induction with
    | mem x hx => exact ⟨0, by rw [pow_zero, one_smul]
                               exact hx⟩
    | zero => exact ⟨0, by rw [smul_zero]
                           exact B.zero_mem⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨k₁, hk₁⟩ := ih₁
      obtain ⟨k₂, hk₂⟩ := ih₂
      refine ⟨k₁ + k₂, ?_⟩
      rw [smul_add]
      exact B.add_mem (by rw [add_comm, pow_add, mul_smul]
                          exact hsmul_more k₂ hk₁)
        (by rw [pow_add, mul_smul]
            exact hsmul_more k₁ hk₂)
    | smul c x _ ih =>
      obtain ⟨k₁, hk₁⟩ := ih
      obtain ⟨k₂, hk₂⟩ := hclear c
      refine ⟨k₁ + k₂, ?_⟩
      have hsc : ((r₀ : K₀) ^ (k₁ + k₂)) • (c • x) =
          (⟨(r₀ : K₀) ^ k₂ * c, hk₂⟩ : R₀) • (((r₀ : K₀) ^ k₁) • x) := by
        change ((r₀ : K₀) ^ (k₁ + k₂)) • (c • x) = ((r₀ : K₀) ^ k₂ * c) • (((r₀ : K₀) ^ k₁) • x)
        rw [smul_smul, smul_smul, pow_add]
        ring_nf
      rw [hsc]
      exact B.smul_mem _ hk₁
  have hspan_adic : Submodule.span K₀ (adicBaseLattice F 𝔭 L₀ : Set (K₀ ⊗[F] U)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
    | tmul c u =>
      have hu_E : u ∈ Submodule.span E (L₀ : Set U) := hfull.1 ▸ Submodule.mem_top
      have h1u_all : ∀ b : E, (1 : K₀) ⊗ₜ[F] (b • u) ∈
          Submodule.span K₀ (adicBaseLattice F 𝔭 L₀ : Set (K₀ ⊗[F] U)) := by
        induction hu_E using Submodule.span_induction with
        | mem x hx =>
          intro a
          obtain ⟨⟨y, s, d, hd, hsd⟩, hy_eq⟩ :=
            IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 E) ℤ⁰) a
          have hax : a • x = ((d : F)⁻¹ : F) • (y • x) := by
            rw [← algebraMap_smul E y x, show algebraMap (𝓞 E) E y = (d : E) * a by
              have h1 : algebraMap (𝓞 E) E y = a * algebraMap (𝓞 E) E s := hy_eq.symm
              rw [h1, ← hsd, ← IsScalarTower.algebraMap_apply ℤ (𝓞 E) E, eq_intCast, mul_comm],
              ← IsScalarTower.algebraMap_smul E ((d : F)⁻¹), ← mul_smul, map_inv₀, map_intCast,
              ← mul_assoc, inv_mul_cancel₀ (Int.cast_ne_zero.mpr
                (mem_nonZeroDivisors_iff_ne_zero.mp hd)), one_mul]
          rw [hax, ← TensorProduct.smul_tmul, Algebra.smul_def,
            ← smul_eq_mul, ← TensorProduct.smul_tmul']
          exact Submodule.smul_mem _ (algebraMap F K₀ ((d : F)⁻¹))
            (Submodule.subset_span (Submodule.subset_span ⟨y • x, L₀.smul_mem y hx, rfl⟩))
        | zero =>
          intro _
          rw [smul_zero, TensorProduct.tmul_zero]
          exact Submodule.zero_mem _
        | add _ _ _ _ h₁ h₂ =>
          intro b
          rw [smul_add, TensorProduct.tmul_add]
          exact Submodule.add_mem _ (h₁ b) (h₂ b)
        | smul a _ _ ih =>
          intro b
          rw [smul_smul]
          exact ih (b * a)
      have h1u : (1 : K₀) ⊗ₜ[F] u ∈
          Submodule.span K₀ (adicBaseLattice F 𝔭 L₀ : Set (K₀ ⊗[F] U)) := by
        simpa only [one_smul] using h1u_all 1
      rw [show c ⊗ₜ[F] u = c • ((1 : K₀) ⊗ₜ[F] u) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ c h1u
  refine ⟨?_, ?_⟩
  · have : Module.Finite (𝓞 E) L₀ := hfull.2
    obtain ⟨m, w, hw_span⟩ := Module.Finite.exists_fin (R := 𝓞 E) (M := L₀)
    choose k_fn hk_fn using fun i : Fin m ↦ hpow_span hspan ((1 : K₀) ⊗ₜ[F] (w i).1)
    let K : ℕ := Finset.univ.sup k_fn
    refine ⟨⟨π₀ ^ K, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero K hπ₀_ne)⟩, fun u hu ↦ ?_⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hw_span ▸ Submodule.mem_top : (⟨u, hu⟩ : L₀) ∈ _)
    have hu_eq : ∑ i ∈ c.support, c i • (w i).1 = u := by
      simpa [Finsupp.sum] using congrArg Subtype.val hc
    rw [← hu_eq, Finset.smul_sum, TensorProduct.tmul_sum]
    refine Λ.sum_mem fun i _ ↦ ?_
    have hcomm : algebraMap (𝓞 F) F (π₀ ^ K) • (c i • (w i).1) =
        algebraMap (𝓞 E) E (c i) • (algebraMap (𝓞 F) F (π₀ ^ K) • (w i).1) := by
      rw [← algebraMap_smul E (c i), ← IsScalarTower.algebraMap_smul E (algebraMap (𝓞 F) F _),
        ← IsScalarTower.algebraMap_smul E (algebraMap (𝓞 F) F _), smul_comm]
    rw [hcomm]
    change (((LinearMap.lsmul E U (algebraMap (𝓞 E) E (c i))).restrictScalars F).baseChange K₀)
      ((1 : K₀) ⊗ₜ[F] (algebraMap (𝓞 F) F (π₀ ^ K) • (w i).1)) ∈ Λ
    refine hOE (c i) _ ?_
    rw [← TensorProduct.smul_tmul, Algebra.smul_def,
      ← smul_eq_mul, ← TensorProduct.smul_tmul', hpow_coe K]
    have hle : k_fn i ≤ K := Finset.le_sup (Finset.mem_univ i)
    rw [show K = (K - k_fn i) + k_fn i by omega, pow_add, mul_smul]
    exact Λ.smul_mem (r₀ ^ (K - k_fn i)) (hk_fn i)
  · obtain ⟨m, z_gen, hz_span⟩ := Module.Finite.exists_fin (R := R₀) (M := Λ)
    choose k_fn hk_fn using fun i : Fin m ↦ hpow_span hspan_adic (z_gen i).1
    let K : ℕ := Finset.univ.sup k_fn
    refine ⟨⟨π₀ ^ K, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero K hπ₀_ne)⟩, fun z hz ↦ ?_⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hz_span ▸ Submodule.mem_top : (⟨z, hz⟩ : Λ) ∈ _)
    have hz_eq : ∑ i ∈ c.support, c i • (z_gen i).1 = z := by
      simpa only [Finsupp.sum, Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hc
    rw [← hz_eq, hpow_coe K, Finset.smul_sum]
    refine (adicBaseLattice F 𝔭 L₀).sum_mem fun i _ ↦ ?_
    have hle : k_fn i ≤ K := Finset.le_sup (Finset.mem_univ i)
    have hsc : ((r₀ : K₀) ^ K) • (c i • (z_gen i).1) =
        (c i * r₀ ^ (K - k_fn i)) • (((r₀ : K₀) ^ k_fn i) • (z_gen i).1) := by
      change ((r₀ : K₀) ^ K) • ((c i : K₀) • (z_gen i).1) =
        ((c i : K₀) * (r₀ : K₀) ^ (K - k_fn i)) • (((r₀ : K₀) ^ k_fn i) • (z_gen i).1)
      rw [smul_smul, smul_smul, mul_assoc, ← pow_add,
        show K - k_fn i + k_fn i = K by omega, mul_comm]
    rw [hsc]
    exact (adicBaseLattice F 𝔭 L₀).smul_mem _ (hk_fn i)

/-- Every `ofNonsplitSubmodule` is `𝓞 E`-stable, and `toNonsplitSubmodule` / `ofNonsplitSubmodule`
are inverse lattice bijections on `𝓞 E`-stable `R_𝔭`-submodules. -/
theorem ofNonsplitSubmodule_oe_stable_and_inv {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup U] [Module E U] [FiniteDimensional E U] [Module F U] [IsScalarTower F E U]
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal] :
    (∀ (Λ₁ : Submodule (Q.adicCompletionIntegers E) (Q.adicCompletion E ⊗[E] U))
      (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] U),
      z ∈ ofNonsplitSubmodule (V := U) hσ hcard1 Q Λ₁ →
      (((LinearMap.lsmul E U (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) z ∈ ofNonsplitSubmodule (V := U) hσ hcard1 Q Λ₁) ∧
    (∀ (Λ₁ : Submodule (Q.adicCompletionIntegers E) (Q.adicCompletion E ⊗[E] U))
      (hOE : ∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] U),
        z ∈ ofNonsplitSubmodule (V := U) hσ hcard1 Q Λ₁ →
        (((LinearMap.lsmul E U (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
          (𝔭.adicCompletion F)) z ∈ ofNonsplitSubmodule (V := U) hσ hcard1 Q Λ₁),
      toNonsplitSubmodule (V := U) hσ hcard1 Q
        (ofNonsplitSubmodule (V := U) hσ hcard1 Q Λ₁) hOE = Λ₁) ∧
    (∀ (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] U))
      (hOE : ∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] U), z ∈ Λ →
        (((LinearMap.lsmul E U (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
          (𝔭.adicCompletion F)) z ∈ Λ),
      ofNonsplitSubmodule (V := U) hσ hcard1 Q
        (toNonsplitSubmodule (V := U) hσ hcard1 Q Λ hOE) = Λ) := by
  let eU := nonsplitVecEquiv (V := U) hσ hcard1 Q
  refine ⟨fun Λ₁ r z hz ↦ ?_, fun Λ₁ hOE ↦ ?_, fun Λ hOE ↦ ?_⟩
  · rw [mem_ofNonsplitSubmodule_iff] at hz ⊢
    rw [nonsplitVecEquiv_actE,
      HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers,
      algebraMap_smul (Q.adicCompletion E)]
    exact Λ₁.smul_mem _ hz
  · ext x
    rw [mem_toNonsplitSubmodule_iff]
    exact ⟨fun ⟨z, hz, heq⟩ ↦ heq ▸ (mem_ofNonsplitSubmodule_iff hσ hcard1 Q).mp hz,
      fun hx ↦ ⟨eU.symm x, (mem_ofNonsplitSubmodule_iff hσ hcard1 Q).mpr
        (by dsimp only [eU]
            rwa [LinearEquiv.apply_symm_apply]),
        eU.apply_symm_apply x⟩⟩
  · ext z
    rw [mem_ofNonsplitSubmodule_iff, mem_toNonsplitSubmodule_iff]
    exact ⟨fun ⟨z', hz', heq⟩ ↦ eU.injective heq ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩

/-- Retraction `ofNonsplitSubmodule (toNonsplitSubmodule Λ hOE) = Λ` on `𝓞 E`-stable lattices. -/
@[scoped simp]
theorem ofNonsplitSubmodule_toNonsplitSubmodule {F E U : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup U] [Module E U] [FiniteDimensional E U] [Module F U] [IsScalarTower F E U]
    {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hcard1 : (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 E)).card = 1)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver 𝔭.asIdeal]
    (Λ : Submodule (𝔭.adicCompletionIntegers F) (𝔭.adicCompletion F ⊗[F] U))
    (hOE : ∀ (r : 𝓞 E) (z : 𝔭.adicCompletion F ⊗[F] U), z ∈ Λ →
      (((LinearMap.lsmul E U (algebraMap (𝓞 E) E r)).restrictScalars F).baseChange
        (𝔭.adicCompletion F)) z ∈ Λ) :
    ofNonsplitSubmodule (V := U) hσ hcard1 Q
      (toNonsplitSubmodule (V := U) hσ hcard1 Q Λ hOE) = Λ :=
  (ofNonsplitSubmodule_oe_stable_and_inv hσ hcard1 Q).2.2 Λ hOE

end InertProjectionLattice

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LocalWittTransporters
