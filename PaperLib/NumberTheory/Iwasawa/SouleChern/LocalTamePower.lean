/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection.DwyerFriedlanderChern
public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.NumberFieldChern
public import PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent

import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.KummerBrauerDescent
import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.GaloisSymbolInjectivity
import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.LocalSymbolImage
import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup

/-!
# Local Tame Power Divisibility and Norm-Bounded Boundary Surjectivity for $K_2$

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
local-global K-theoretic bridge theorems:

1. **Universe-Polymorphic DVR Unit Decomposition and Tame Symbol Bridge (`dvr_unit_decomp`,
   `local_tame_milnor`)**: decomposes units over Dedekind fraction fields into coprime ratios times
   uniformizer powers and identifies `algebraicK2LocalTameHom` on Steinberg symbols with
   `primeTameSymbol`.
2. **Odd-Prime Unramified Local Tame Power Divisibility (`local_tame_pow`)**:
   when an odd prime power `ℓ ^ m` (`m ≥ 1`, `ℓ ≠ 2`) divides `|(𝓞 F₀ / 𝔭)ˣ|` outside `S` and the
   mod-`ℓ^m` Galois symbol of `x` comes from `S`-unramified cohomology, `∂_v(x)` is an `ℓ^m`-th
   power.
3. **Bass–Tate–Minkowski–Thue Boundary Surjectivity and Symbol Compatibility
   (`surjective_norm_boundary`, `limit_proj_symbol`, `padic_symbol_range`)**.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
open PaperLib.Algebra.KTheory (AlgebraicK2)
open IsLocalRing ValuativeRel TauCeti.ClassFieldTheory TauCeti.ContCohomology
open PaperLib.Algebra.KTheory.DedekindTame PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection
open PaperLib.NumberTheory.Iwasawa.DedekindTameFiniteness PaperLib.Iwasawa.TateTwistTower
  PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport
open scoped PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport BigOperators DirectSum
  NumberField
open scoped TensorProduct Topology

open PaperLib
open PaperLib.NumberTheory.Iwasawa.TameKernelFinite
open PaperLib.NumberTheory.Iwasawa.TameKernelSequence
open PaperLib.TateGaloisSymbol PaperLib.NumberTheory.Iwasawa.MatsumotoSteinberg
open PaperLib.Iwasawa

namespace PaperLib.NumberTheory.Iwasawa.SouleChern.LocalTamePower

attribute [local instance]
  Iwasawa.CyclotomicTwist.PadicTateLine.instAddCommGroup
  Iwasawa.CyclotomicTwist.PadicTateLine.instSMulPadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instModulePadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instTopologicalSpace
  Iwasawa.CyclotomicTwist.PadicTateLine.instT2Space
  Iwasawa.CyclotomicTwist.PadicTateLine.instCompactSpace
  Iwasawa.CyclotomicTwist.PadicTateLine.instIsTopologicalAddGroup
  Iwasawa.CyclotomicTwist.PadicTateLine.instContinuousSMulPadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instSMulG
  Iwasawa.CyclotomicTwist.PadicTateLine.instDistribMulActionG
  Iwasawa.CyclotomicTwist.PadicTateLine.instSMulCommClassGPadicInt
  Iwasawa.CyclotomicTwist.PadicTateLine.instContinuousSMulG

universe u

/-- **Dedekind Height-One Uniformizer-Unit Decomposition**: every unit `c : Fˣ` of the fraction
field of a Dedekind domain `R` decomposes at a height-one prime `v` with uniformizer `ϖ` as a ratio
of `v`-adic integer units times an integer power of `ϖ` (`\label{thm:sc-ltp-dvr-milnor}`). -/
theorem dvr_unit_decomp {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (v : HeightOneSpectrum R) {ϖ : R} (hϖ : v.intValuation ϖ = WithZero.exp (-1 : ℤ))
    (hϖF : algebraMap R F ϖ ≠ 0) (c : Fˣ) :
    ∃ (r s : R) (hr : r ∉ v.asIdeal) (hs : s ∉ v.asIdeal) (k : ℤ),
      c = Units.mk0 (algebraMap R F r)
            ((map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr
              fun h0 ↦ hr (h0 ▸ v.asIdeal.zero_mem)) *
          (Units.mk0 (algebraMap R F s)
            ((map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr
              fun h0 ↦ hs (h0 ▸ v.asIdeal.zero_mem)))⁻¹ *
          Units.mk0 (algebraMap R F ϖ) hϖF ^ k := by
  let Av := v.valuationSubringAtPrime F
  have _ : IsLocalization.AtPrime Av v.asIdeal :=
    inferInstanceAs (IsLocalization v.asIdeal.primeCompl Av)
  have _ : IsDiscreteValuationRing Av :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot Av
  have hϖ_irr : Irreducible (algebraMap R Av ϖ) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    apply le_antisymm
    · intro z₀ hz₀
      obtain ⟨⟨r, s⟩, hzs⟩ := IsLocalization.surj v.asIdeal.primeCompl z₀
      have hr_mem : r ∈ v.asIdeal := by
        rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff Av v.asIdeal, ← hzs]
        exact Ideal.mul_mem_right _ _ hz₀
      rw [Ideal.mem_span_singleton]
      obtain ⟨us, hus⟩ : IsUnit (algebraMap R Av s) := IsLocalization.map_units Av s
      by_cases hr0 : r = 0
      · subst hr0
        have hz_eq0 : z₀ * (us : Av) = 0 := by
          rw [hus]
          simpa using hzs
        exact ⟨0, by simpa using congrArg (· * (↑us⁻¹ : Av)) hz_eq0⟩
      · have hr_le : v.intValuation r ≤ v.intValuation ϖ :=
          hϖ ▸ (v.intValuation_le_pow_iff_mem r 1).mpr (by simpa using hr_mem)
        let qF : F := algebraMap R F r / algebraMap R F ϖ
        have hq_mem : qF ∈ Av := by
          change qF ∈ v.valuationSubringAtPrime F
          rw [v.valuationSubringAtPrime_eq_valuationSubring,
            Valuation.mem_valuationSubring_iff, map_div₀,
            v.valuation_of_algebraMap (K := F), v.valuation_of_algebraMap (K := F)]
          exact div_le_one_of_le₀ hr_le zero_le
        let q : Av := ⟨qF, hq_mem⟩
        have hr_eq : algebraMap R Av r = algebraMap R Av ϖ * q :=
          Subtype.ext (mul_div_cancel₀ (algebraMap R F r) hϖF).symm
        refine ⟨q * ↑us⁻¹, mul_right_cancel₀ us.ne_zero ?_⟩
        rw [hus, hzs, hr_eq, mul_assoc, mul_assoc, ← hus]
        change algebraMap R Av ϖ * q =
          algebraMap R Av ϖ * (q * ((↑us⁻¹ : Av) * ↑us))
        rw [Units.inv_mul, mul_one]
    · rw [Ideal.span_singleton_le_iff_mem,
        IsLocalization.AtPrime.to_map_mem_maximal_iff Av v.asIdeal,
        ← v.intValuation_lt_one_iff_mem, hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
  obtain ⟨k, u, hc_smul⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ_irr c.ne_zero
  obtain ⟨⟨r, s⟩, hus⟩ := IsLocalization.surj v.asIdeal.primeCompl (u : Av)
  have hs_not : (s : R) ∉ v.asIdeal := s.2
  have hr_not : r ∉ v.asIdeal := fun hr_in ↦ by
    have hmem_max : algebraMap R Av r ∈ IsLocalRing.maximalIdeal Av :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff Av v.asIdeal r).mpr hr_in
    rw [← hus] at hmem_max
    have hs_mem : algebraMap R Av s ∈ IsLocalRing.maximalIdeal Av := by
      have hm := Ideal.mul_mem_left (IsLocalRing.maximalIdeal Av) (↑u⁻¹ : Av) hmem_max
      rwa [← mul_assoc, Units.inv_mul, one_mul] at hm
    exact hs_not ((IsLocalization.AtPrime.to_map_mem_maximal_iff Av v.asIdeal s).mp hs_mem)
  have hsF : algebraMap R F (s : R) ≠ 0 :=
    (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr
      fun h0 ↦ hs_not (h0 ▸ v.asIdeal.zero_mem)
  have husF : (u : F) * algebraMap R F (s : R) = algebraMap R F r :=
    congrArg Subtype.val hus
  refine ⟨r, s, hr_not, hs_not, k, Units.ext ?_⟩
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_zpow_eq_zpow_val]
  have hu_div : (u : F) = algebraMap R F r * (algebraMap R F (s : R))⁻¹ := by
    rw [← husF, mul_inv_cancel_right₀ hsF]
  have hcoe_ϖ : ((algebraMap R Av ϖ : Av) : F) = algebraMap R F ϖ :=
    (IsScalarTower.algebraMap_apply R Av F ϖ).symm
  have hc_val : (c : F) = (u : F) * algebraMap R F ϖ ^ k := by
    simpa [Units.smul_def, Algebra.smul_def, hcoe_ϖ] using hc_smul
  rw [hc_val, hu_div]

/-- **Steinberg-Symbol Identification for `algebraicK2LocalTameHom`**: evaluating
`algebraicK2LocalTameHom (𝓞 F) F v` on a Milnor symbol `milnorSym c d` recovers `primeTameSymbol`
(`\label{thm:sc-ltp-dvr-milnor}`). -/
theorem local_tame_milnor
    (F : Type u) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (c d : Fˣ) :
    (algebraicK2LocalTameHom (𝓞 F) F v
      (Additive.ofMul (Algebra.KTheory.milnorSym c d))).toMul =
    primeTameSymbol (𝓞 F) F v c d := by
  have hresEquiv : ∀ r : IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal),
      (LocalizationInvariance.quotientEquivResidueField (𝓞 F) v).symm r =
        primeResidueRingEquiv (𝓞 F) v r := fun r ↦ by
    obtain ⟨c₀, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨⟨r₀, s₀⟩, rfl⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl c₀
    have hs_mk : Ideal.Quotient.mk v.asIdeal (s₀ : 𝓞 F) ≠ 0 :=
      fun h0 ↦ s₀.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hmul : IsLocalization.mk' (Localization.AtPrime v.asIdeal) r₀ s₀ *
        algebraMap (𝓞 F) (Localization.AtPrime v.asIdeal) (s₀ : 𝓞 F) =
        algebraMap (𝓞 F) (Localization.AtPrime v.asIdeal) r₀ :=
      (mul_comm _ _).trans (IsLocalization.mk'_spec' _ r₀ s₀)
    let φ₁ := (LocalizationInvariance.quotientEquivResidueField (𝓞 F) v).symm
    let φ₂ := primeResidueRingEquiv (𝓞 F) v
    have hφ₁_alg : ∀ z₀ : 𝓞 F,
        φ₁ (IsLocalRing.residue (Localization.AtPrime v.asIdeal) (algebraMap _ _ z₀)) =
          Ideal.Quotient.mk v.asIdeal z₀ := fun z₀ ↦ by
      apply (LocalizationInvariance.quotientEquivResidueField (𝓞 F) v).injective
      rw [RingEquiv.apply_symm_apply,
        LocalizationInvariance.quotientEquivResidueField_apply]
      rfl
    have hφ₂_alg : ∀ z₀ : 𝓞 F,
        φ₂ (IsLocalRing.residue (Localization.AtPrime v.asIdeal) (algebraMap _ _ z₀)) =
          Ideal.Quotient.mk v.asIdeal z₀ :=
      primeResidueRingEquiv_residue_algebraMap (𝓞 F) v
    have h1 := congrArg (fun z₀ ↦ φ₁ (IsLocalRing.residue _ z₀)) hmul
    rw [map_mul, map_mul, hφ₁_alg (s₀ : 𝓞 F), hφ₁_alg r₀] at h1
    have h2 := congrArg (fun z₀ ↦ φ₂ (IsLocalRing.residue _ z₀)) hmul
    rw [map_mul, map_mul, hφ₂_alg (s₀ : 𝓞 F), hφ₂_alg r₀] at h2
    exact mul_right_cancel₀ hs_mk (h1.trans h2.symm)
  rw [algebraicK2LocalTameHom_eq_symm_heightOneTameHom,
    algebraicK2FieldAddEquivMilnor_milnorSym,
    DedekindBoundary.heightOneTameHom_milnorSymbolTwo]
  apply Units.ext
  rw [primeTameSymbol_def, coe_primeResidueUnitsEquiv]
  exact hresEquiv _


private theorem hasEnoughRoots_of_dvd (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {ℓ m : ℕ} [hℓ : Fact ℓ.Prime]
    (hchar : ringChar 𝓀[K] ≠ ℓ) (hdvd : ℓ ^ m ∣ Nat.card 𝓀[K]ˣ) :
    ∃ ζ : K, IsPrimitiveRoot ζ (ℓ ^ m) := by
  have _ : NeZero (ℓ ^ m) := ⟨pow_ne_zero m hℓ.out.ne_zero⟩
  have hm_ndvd : ¬ ringChar 𝓀[K] ∣ ℓ ^ m :=
    TateTameCompat.not_ringChar_dvd_prime_pow K hℓ.out hchar m
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := 𝓀[K]ˣ)
  let q : ℕ := Nat.card 𝓀[K]ˣ / ℓ ^ m
  have hmul : q * ℓ ^ m = orderOf g := by
    rw [hg, mul_comm]
    exact Nat.mul_div_cancel' hdvd
  have hq_pos : 0 < q := by
    refine Nat.pos_of_ne_zero fun hq0 ↦ ?_
    rw [hq0, zero_mul] at hmul
    exact (Nat.card_pos (α := 𝓀[K]ˣ)).ne' (hg.symm.trans hmul.symm)
  let η₀ : 𝓀[K]ˣ := g ^ q
  have hη₀_pow : η₀ ^ (ℓ ^ m) = 1 := by
    dsimp only [η₀]
    rw [← pow_mul, hmul, pow_orderOf_eq_one]
  have hη₀_ord : orderOf η₀ = ℓ ^ m := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hη₀_pow) ?_
    have hdvd_ord : orderOf g ∣ q * orderOf η₀ := by
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul]
      exact pow_orderOf_eq_one η₀
    rw [← hmul] at hdvd_ord
    exact Nat.dvd_of_mul_dvd_mul_left hq_pos hdvd_ord
  let η : rootsOfUnity (ℓ ^ m) 𝓀[K] := ⟨η₀, (mem_rootsOfUnity _ _).mpr hη₀_pow⟩
  let ζu : rootsOfUnity (ℓ ^ m) K := (TateTameCompat.residueRootsEquiv K hm_ndvd).symm η
  have hζu_ord : orderOf (ζu : Kˣ) = ℓ ^ m := by
    have hsub_ord : orderOf ζu = orderOf η :=
      MulEquiv.orderOf_eq (TateTameCompat.residueRootsEquiv K hm_ndvd).symm η
    have h1 : orderOf (ζu : Kˣ) = orderOf ζu := Subgroup.orderOf_coe ζu
    have h2 : orderOf (η : 𝓀[K]ˣ) = orderOf η := Subgroup.orderOf_coe η
    exact h1.trans (hsub_ord.trans (h2.symm.trans hη₀_ord))
  have hζu_prim : IsPrimitiveRoot (ζu : Kˣ) (ℓ ^ m) := IsPrimitiveRoot.iff_orderOf.mpr hζu_ord
  exact ⟨((ζu : Kˣ) : K), IsPrimitiveRoot.coe_units_iff.mpr hζu_prim⟩

private theorem bijective_localMilnorTameMod_oddPrime (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hchar : ringChar 𝓀[K] ≠ ℓ) (m : ℕ) :
    Function.Bijective (TateGaloisSymbol.localMilnorTameMod K (ℓ ^ m)) := by
  have hmu : IsUnit (((ℓ ^ m : ℕ) : 𝒪[K])) :=
    IsLocalRing.isUnit_natCast_iff_not_dvd.mpr
      (TateTameCompat.not_ringChar_dvd_prime_pow K hℓ.out hchar m)
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer K
  have hϖ_val : normalizedValuation K ϖ = Multiplicative.ofAdd 1 := (isUniformizer_def ϖ).mp hϖ
  have hunit_pow : ∀ u₁ : Kˣ, u₁ ∈ TauCeti.unitFiltration K 1 →
      ∀ b : Kˣ, MilnorK2Mod.symbol (ℓ ^ m) u₁ b = 0 ∧ MilnorK2Mod.symbol (ℓ ^ m) b u₁ = 0 :=
    fun u₁ hu₁ b ↦ by
      obtain ⟨c, hc⟩ := TauCeti.unitFiltration_one_le_range_powMonoidHom_of_isUnit hmu hu₁
      rw [powMonoidHom_apply] at hc
      rw [← hc]
      exact ⟨MilnorK2Mod.symbol_pow_self_left (ℓ ^ m) c b,
        MilnorK2Mod.symbol_pow_self_right (ℓ ^ m) b c⟩
  have hunit_unit : ∀ u w : Kˣ, u ∈ TauCeti.unitFiltration K 0 →
      w ∈ TauCeti.unitFiltration K 0 → MilnorK2Mod.symbol (ℓ ^ m) u w = 0 :=
    fun u w hu hw ↦ by
      let ζu := TauCeti.unitFiltrationZeroEquivProd K ⟨u, hu⟩
      let ζw := TauCeti.unitFiltrationZeroEquivProd K ⟨w, hw⟩
      have hu_eq : u = (ζu.1 : Kˣ) * (ζu.2 : Kˣ) := by
        have h1 := TauCeti.coe_unitFiltrationZeroEquivProd_symm_apply K ζu
        rw [ContinuousMulEquiv.symm_apply_apply] at h1
        simpa using h1
      have hw_eq : w = (ζw.1 : Kˣ) * (ζw.2 : Kˣ) := by
        have h1 := TauCeti.coe_unitFiltrationZeroEquivProd_symm_apply K ζw
        rw [ContinuousMulEquiv.symm_apply_apply] at h1
        simpa using h1
      rw [hu_eq, hw_eq, MilnorK2Mod.symbol_mul_left, MilnorK2Mod.symbol_mul_right,
        (hunit_pow (ζu.2 : Kˣ) ζu.2.2 _).1, (hunit_pow (ζw.2 : Kˣ) ζw.2.2 _).2,
        add_zero, add_zero]
      have hN_ne : Nat.card 𝓀[K] - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Finite.one_lt_card
      have _ : NeZero (Nat.card 𝓀[K] - 1) := ⟨hN_ne⟩
      obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := rootsOfUnity (Nat.card 𝓀[K] - 1) K)
      obtain ⟨iu, hiu⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ ζu.1)
      obtain ⟨iw, hiw⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ ζw.1)
      have hcu : (ζu.1 : Kˣ) = (g₀ : Kˣ) ^ iu := by
        rw [← hiu]
        rfl
      have hcw : (ζw.1 : Kˣ) = (g₀ : Kˣ) ^ iw := by
        rw [← hiw]
        rfl
      rw [hcu, hcw, MilnorK2Mod.symbol_zpow_left, MilnorK2Mod.symbol_zpow_right, smul_smul]
      have h2self : 2 • MilnorK2Mod.symbol (ℓ ^ m) (g₀ : Kˣ) (g₀ : Kˣ) = 0 := by
        rw [← MilnorK2Mod.mk_symbol, ← map_nsmul]
        have hself : 2 • MilnorK2.symbol (g₀ : Kˣ) (g₀ : Kˣ) = 0 := by
          have hs : MilnorK2.symbol (g₀ : Kˣ) (g₀ : Kˣ) =
              MilnorK2.symbol (-1 : Kˣ) (g₀ : Kˣ) :=
            MilnorK2.symbol_self_eq_symbol_neg_one_left (g₀ : Kˣ)
          rw [hs, ← MilnorK2.symbol_pow_left]
          have hsq : (-1 : Kˣ) ^ 2 = 1 := Units.ext (by simp)
          rw [hsq, MilnorK2.symbol_one_left]
        rw [hself, map_zero]
      have hm_self : (ℓ ^ m) • MilnorK2Mod.symbol (ℓ ^ m) (g₀ : Kˣ) (g₀ : Kˣ) = 0 :=
        MilnorK2Mod.nsmul_eq_zero _
      obtain ⟨k, hk⟩ := (hℓ.out.odd_of_ne_two hℓ2).pow (n := m)
      have hg_zero : MilnorK2Mod.symbol (ℓ ^ m) (g₀ : Kˣ) (g₀ : Kˣ) = 0 := by
        have hm_self' : (2 * k + 1) • MilnorK2Mod.symbol (ℓ ^ m) (g₀ : Kˣ) (g₀ : Kˣ) = 0 :=
          hk ▸ hm_self
        rw [add_nsmul, one_nsmul, mul_comm 2 k, mul_nsmul', h2self, smul_zero, zero_add]
          at hm_self'
        exact hm_self'
      rw [hg_zero, zsmul_zero]
  let teichUnit : 𝓀[K]ˣ →* Kˣ :=
    (TauCeti.unitFiltration K 0).subtype.comp
      (TauCeti.unitFiltrationZeroEquivIntegerUnits.symm.toMonoidHom.comp
        (teichmuller 𝒪[K]))
  let secRaw : 𝓀[K]ˣ →* Multiplicative (MilnorK2Mod K (ℓ ^ m)) :=
    { toFun := fun r ↦ Multiplicative.ofAdd (MilnorK2Mod.symbol (ℓ ^ m) (teichUnit r) ϖ)
      map_one' := by rw [map_one, MilnorK2Mod.symbol_one_left, ofAdd_zero]
      map_mul' := fun r₁ r₂ ↦ by
        rw [map_mul, MilnorK2Mod.symbol_mul_left, ofAdd_add] }
  let sec : Additive (𝓀[K]ˣ ⧸ TauCeti.powerSubgroup 𝓀[K]ˣ (ℓ ^ m)) →+ MilnorK2Mod K (ℓ ^ m) :=
    MonoidHom.toAdditive
      (QuotientGroup.lift (TauCeti.powerSubgroup 𝓀[K]ˣ (ℓ ^ m)) secRaw fun r hr ↦ by
        obtain ⟨s, rfl⟩ := (TauCeti.mem_powerSubgroup_iff (ℓ ^ m)).mp hr
        rw [MonoidHom.mem_ker, map_pow]
        dsimp only [secRaw, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [← ofAdd_nsmul, MilnorK2Mod.nsmul_eq_zero, ofAdd_zero])
  have hsec_unit : ∀ u : Kˣ, (hu : u ∈ TauCeti.unitFiltration K 0) →
      sec (Additive.ofMul (QuotientGroup.mk (TateTameCompat.unitResidue K ⟨u, hu⟩))) =
        MilnorK2Mod.symbol (ℓ ^ m) u ϖ := fun u hu ↦ by
    let r := TateTameCompat.unitResidue K ⟨u, hu⟩
    let u₀ : TauCeti.unitFiltration K 0 :=
      TauCeti.unitFiltrationZeroEquivIntegerUnits.symm (teichmuller 𝒪[K] r)
    have hu₀_res : TateTameCompat.unitResidue K u₀ = r := by
      apply Units.ext
      have hy : ((teichmuller 𝒪[K] r : 𝒪[K]) : K) = ((u₀ : Kˣ) : K) := by
        simp [u₀]
      rw [TateTameCompat.coe_unitResidue_of_coe_eq u₀ (teichmuller 𝒪[K] r : 𝒪[K]) hy]
      exact residue_teichmuller 𝒪[K] r
    have hdiff_mem1 : u * (u₀ : Kˣ)⁻¹ ∈ TauCeti.unitFiltration K 1 := by
      have hmem0 : u * (u₀ : Kˣ)⁻¹ ∈ TauCeti.unitFiltration K 0 :=
        Subgroup.mul_mem _ hu (Subgroup.inv_mem _ u₀.2)
      refine (TateTameCompat.unitResidue_eq_one_iff_mem_unitFiltration_one
        ⟨u * (u₀ : Kˣ)⁻¹, hmem0⟩).mp ?_
      have hmul : (⟨u * (u₀ : Kˣ)⁻¹, hmem0⟩ : TauCeti.unitFiltration K 0) = ⟨u, hu⟩ * u₀⁻¹ :=
        rfl
      rw [hmul, map_mul, map_inv, hu₀_res]
      exact mul_inv_cancel r
    have h0 := (hunit_pow (u * (u₀ : Kˣ)⁻¹) hdiff_mem1 ϖ).1
    rw [MilnorK2Mod.symbol_mul_left, MilnorK2Mod.symbol_inv_left] at h0
    exact (sub_eq_zero.mp (by rwa [← sub_eq_add_neg] at h0)).symm
  have hleft : sec.comp (TateGaloisSymbol.localMilnorTameMod K (ℓ ^ m)) = AddMonoidHom.id _ := by
    refine MilnorK2Mod.hom_ext fun a b ↦ ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, TateGaloisSymbol.localMilnorTameMod_symbol]
    let α : ℤ := TateTameCompat.localOrd K a
    let β : ℤ := TateTameCompat.localOrd K b
    obtain ⟨ua, hua, ha⟩ : ∃ ua : Kˣ, ua ∈ TauCeti.unitFiltration K 0 ∧ a = ϖ ^ α * ua :=
      ⟨a * ϖ ^ (-α), TauCeti.mul_zpow_neg_mem_unitFiltration_zero hϖ_val a, by
        rw [mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]⟩
    obtain ⟨ub, hub, hb⟩ : ∃ ub : Kˣ, ub ∈ TauCeti.unitFiltration K 0 ∧ b = ϖ ^ β * ub :=
      ⟨b * ϖ ^ (-β), TauCeti.mul_zpow_neg_mem_unitFiltration_zero hϖ_val b, by
        rw [mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]⟩
    have hneg1 : (-1 : Kˣ) ∈ TauCeti.unitFiltration K 0 :=
      TauCeti.rootsOfUnity_le_unitFiltration_zero K two_ne_zero (by simp)
    let uComb : Kˣ := (-1 : Kˣ) ^ (α * β) * ua ^ β * ub ^ (-α)
    have huComb : uComb ∈ TauCeti.unitFiltration K 0 :=
      Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hneg1 (α * β)) (Subgroup.zpow_mem _ hua β))
        (Subgroup.zpow_mem _ hub (-α))
    have htame_eq : TateTameCompat.localTameSymbol K a b =
        TateTameCompat.unitResidue K ⟨uComb, huComb⟩ := by
      rw [ha, hb, TateTameCompat.localTameSymbol_mul_left,
        TateTameCompat.localTameSymbol_mul_right, TateTameCompat.localTameSymbol_mul_right,
        TateTameCompat.localTameSymbol_zpow_left, TateTameCompat.localTameSymbol_zpow_right,
        TateTameCompat.localTameSymbol_zpow_left, TateTameCompat.localTameSymbol_zpow_right,
        ← zpow_mul, TateTameCompat.localTameSymbol_eq_one_of_mem_unitFiltration_zero hua hub,
        mul_one, TateTameCompat.localTameSymbol_uniformizer_self hϖ,
        TateTameCompat.localTameSymbol_uniformizer_unit hϖ hub,
        TateTameCompat.localTameSymbol_unit_uniformizer hua hϖ]
      have hres_neg1 : TateTameCompat.unitResidue K ⟨-1, hneg1⟩ = -1 := by
        apply Units.ext
        simpa using TateTameCompat.coe_unitResidue_of_coe_eq
          (⟨-1, hneg1⟩ : TauCeti.unitFiltration K 0) (-1 : 𝒪[K]) (by simp)
      have hsub_comb : (⟨uComb, huComb⟩ : TauCeti.unitFiltration K 0) =
          ⟨-1, hneg1⟩ ^ (α * β) * ⟨ua, hua⟩ ^ β * ⟨ub, hub⟩ ^ (-α) := rfl
      rw [hsub_comb, map_mul, map_mul, map_zpow, map_zpow, map_zpow, hres_neg1, zpow_neg, inv_zpow,
        mul_comm β α, mul_right_comm]
    rw [htame_eq, hsec_unit uComb huComb]
    have hϖϖ : MilnorK2Mod.symbol (ℓ ^ m) ϖ ϖ = MilnorK2Mod.symbol (ℓ ^ m) (-1 : Kˣ) ϖ := by
      rw [← MilnorK2Mod.mk_symbol, ← MilnorK2Mod.mk_symbol,
        MilnorK2.symbol_self_eq_symbol_neg_one_left]
    have hswap : MilnorK2Mod.symbol (ℓ ^ m) ϖ ub = -MilnorK2Mod.symbol (ℓ ^ m) ub ϖ := by
      rw [← MilnorK2Mod.mk_symbol, ← MilnorK2Mod.mk_symbol, MilnorK2.symbol_swap, map_neg]
    conv_rhs =>
      rw [ha, hb, MilnorK2Mod.symbol_mul_left, MilnorK2Mod.symbol_mul_right,
        MilnorK2Mod.symbol_mul_right, MilnorK2Mod.symbol_zpow_left, MilnorK2Mod.symbol_zpow_right,
        MilnorK2Mod.symbol_zpow_left, MilnorK2Mod.symbol_zpow_right, smul_smul,
        hunit_unit ua ub hua hub, add_zero, hϖϖ, hswap, zsmul_neg, ← neg_zsmul]
    dsimp only [uComb]
    rw [MilnorK2Mod.symbol_mul_left, MilnorK2Mod.symbol_mul_left, MilnorK2Mod.symbol_zpow_left,
      MilnorK2Mod.symbol_zpow_left, MilnorK2Mod.symbol_zpow_left]
    abel
  have hinj : Function.Injective (TateGaloisSymbol.localMilnorTameMod K (ℓ ^ m)) :=
    Function.LeftInverse.injective (fun z ↦ DFunLike.congr_fun hleft z)
  exact ⟨hinj, TateGaloisSymbol.localMilnorTameMod_surjective K (ℓ ^ m)⟩

private theorem bijective_local_galoisSymbol_oddPrime (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ℓ m : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hchar : ringChar 𝓀[K] ≠ ℓ) (hm_pos : 1 ≤ m)
    (hdvd : ℓ ^ m ∣ Nat.card 𝓀[K]ˣ) (hmK : IsUnit ((ℓ ^ m : ℕ) : K)) :
    Function.Bijective (TateGaloisSymbol.galoisSymbol K (ℓ ^ m) hmK) := by
  have _ : NeZero (ℓ ^ m) := ⟨pow_ne_zero m hℓ.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := hasEnoughRoots_of_dvd K hchar hdvd
  let tr : continuousCohomology 2 (muNRep (ℓ ^ m) K) ≃+ ZMod (ℓ ^ m) :=
    h2MuEquivZMod K hζ.neZero'.out.isUnit
  let eTarget : H2 (AbsoluteGaloisGroup K) (TateCupSteinberg.MuTensorTwo K (ℓ ^ m)) ≃+
      ZMod (ℓ ^ m) :=
    (TateCupSteinberg.zetaContractionH2Equiv ζ hζ).trans
      ((TauCeti.ClassFieldTheory.muNRepH2Equiv (ℓ ^ m) K).trans tr)
  obtain ⟨a, u, hne⟩ :=
    PaperLib.TateGaloisSymbol.LocalImage.exists_pow_pred_nsmul_localSymbol_ne_zero K hm_pos hζ tr
  have htop : AddSubgroup.zmultiples
      (localSymbol (kummerCupPairing ζ hζ) tr
        (kummerClass K hζ.neZero'.out.isUnit a)
        (kummerClass K hζ.neZero'.out.isUnit u)) = ⊤ :=
    PaperLib.TateGaloisSymbol.LocalImage.zmultiples_eq_top_of_pow_pred_nsmul_ne_zero hm_pos hne
  have heval : eTarget (TateGaloisSymbol.galoisSymbol K (ℓ ^ m) hmK
      (MilnorK2Mod.symbol (ℓ ^ m) a u)) =
      localSymbol (kummerCupPairing ζ hζ) tr
        (kummerClass K hζ.neZero'.out.isUnit a)
        (kummerClass K hζ.neZero'.out.isUnit u) := by
    rw [localSymbol_apply]
    apply congrArg tr
    apply TauCeti.ClassFieldTheory.h2MuToBr_injective (ℓ ^ m) K hmK
    have hlhs : TauCeti.ClassFieldTheory.h2MuToBr (ℓ ^ m) K
        (TauCeti.ClassFieldTheory.muNRepH2Equiv (ℓ ^ m) K
          (TateCupSteinberg.zetaContractionH2Equiv ζ hζ
            (TateGaloisSymbol.galoisSymbol K (ℓ ^ m) hmK (MilnorK2Mod.symbol (ℓ ^ m) a u)))) =
        TauCeti.ClassFieldTheory.kummerBrauerClass ζ hζ a u := by
      rw [TateCupSteinberg.zetaContractionH2Equiv_apply,
        ← TateGaloisSymbol.brauerGaloisSymbol_apply]
      exact TateGaloisSymbol.brauerGaloisSymbol_symbol K (ℓ ^ m) hmK ζ hζ a u
    exact hlhs.trans (TauCeti.ClassFieldTheory.kummerBrauerClass_def ζ hζ a u)
  have hsurj : Function.Surjective (TateGaloisSymbol.galoisSymbol K (ℓ ^ m) hmK) := fun y ↦ by
    have hmem : eTarget y ∈ AddSubgroup.zmultiples
        (localSymbol (kummerCupPairing ζ hζ) tr
          (kummerClass K hζ.neZero'.out.isUnit a)
          (kummerClass K hζ.neZero'.out.isUnit u)) := by
      rw [htop]
      exact AddSubgroup.mem_top _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    refine ⟨k • MilnorK2Mod.symbol (ℓ ^ m) a u, eTarget.injective ?_⟩
    have h1 := (TateGaloisSymbol.galoisSymbol K (ℓ ^ m) hmK).map_zsmul k
      (MilnorK2Mod.symbol (ℓ ^ m) a u)
    have h2 : eTarget (k • TateGaloisSymbol.galoisSymbol K (ℓ ^ m) hmK
        (MilnorK2Mod.symbol (ℓ ^ m) a u)) =
        k • eTarget (TateGaloisSymbol.galoisSymbol K (ℓ ^ m) hmK
          (MilnorK2Mod.symbol (ℓ ^ m) a u)) :=
      eTarget.toAddMonoidHom.map_zsmul k _
    exact (congrArg eTarget h1).trans (h2.trans ((congrArg (k • ·) heval).trans hk))
  have hbij_tame := bijective_localMilnorTameMod_oddPrime K hℓ2 hchar m
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := 𝓀[K]ˣ)
  let cycSurj : ZMod (ℓ ^ m) → 𝓀[K]ˣ ⧸ TauCeti.powerSubgroup 𝓀[K]ˣ (ℓ ^ m) :=
    fun z ↦ (QuotientGroup.mk g₀) ^ z.val
  have hcycSurj : Function.Surjective cycSurj := fun q ↦ by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ r)
    let M : ℤ := (ℓ ^ m : ℕ)
    have hM_pos : 0 < M := Nat.cast_pos.mpr (pow_pos hℓ.out.pos m)
    have hnonneg : 0 ≤ k % M := Int.emod_nonneg k hM_pos.ne'
    have hlt : k % M < M := Int.emod_lt_of_pos k hM_pos
    let n : ℕ := (k % M).toNat
    have hn_cast : (n : ℤ) = k % M := Int.toNat_of_nonneg hnonneg
    have hn_lt : n < ℓ ^ m := by
      have h1 : (n : ℤ) < (ℓ ^ m : ℕ) := hn_cast.trans_lt hlt
      exact Nat.cast_lt.mp h1
    refine ⟨(n : ZMod (ℓ ^ m)), ?_⟩
    dsimp only [cycSurj]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn_lt, QuotientGroup.mk_zpow]
    have hdiv := (Int.emod_add_mul_ediv k M).symm
    conv_rhs => rw [hdiv, ← hn_cast, zpow_add, zpow_natCast, mul_comm M, zpow_mul, zpow_natCast]
    have hpow1 : (((QuotientGroup.mk g₀ : 𝓀[K]ˣ ⧸ TauCeti.powerSubgroup 𝓀[K]ˣ (ℓ ^ m)) ^
        (k / M)) ^ (ℓ ^ m)) = 1 := by
      rw [← QuotientGroup.mk_zpow, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
        TauCeti.mem_powerSubgroup_iff]
      exact ⟨g₀ ^ (k / M), rfl⟩
    rw [hpow1, mul_one]
  have _ : Finite (𝓀[K]ˣ ⧸ TauCeti.powerSubgroup 𝓀[K]ˣ (ℓ ^ m)) :=
    Finite.of_surjective cycSurj hcycSurj
  have _ : Finite (Additive (𝓀[K]ˣ ⧸ TauCeti.powerSubgroup 𝓀[K]ˣ (ℓ ^ m))) :=
    Finite.of_equiv _ Additive.ofMul
  have _ : Finite (MilnorK2Mod K (ℓ ^ m)) :=
    Finite.of_equiv _ (Equiv.ofBijective _ hbij_tame).symm
  have _ : Finite (H2 (AbsoluteGaloisGroup K) (TateCupSteinberg.MuTensorTwo K (ℓ ^ m))) :=
    Finite.of_equiv _ eTarget.symm.toEquiv
  let _ : Fintype (MilnorK2Mod K (ℓ ^ m)) := Fintype.ofFinite _
  let _ : Fintype (H2 (AbsoluteGaloisGroup K) (TateCupSteinberg.MuTensorTwo K (ℓ ^ m))) :=
    Fintype.ofFinite _
  have hcard_le : Nat.card (MilnorK2Mod K (ℓ ^ m)) ≤ ℓ ^ m := by
    rw [Nat.card_congr (Equiv.ofBijective _ hbij_tame), Nat.card_congr Additive.toMul]
    exact (Nat.card_le_card_of_surjective cycSurj hcycSurj).trans_eq (Nat.card_zmod (ℓ ^ m))
  have hcard_cod : Nat.card
      (H2 (AbsoluteGaloisGroup K) (TateCupSteinberg.MuTensorTwo K (ℓ ^ m))) = ℓ ^ m := by
    rw [Nat.card_congr eTarget.toEquiv, Nat.card_zmod]
  have hcard_ge₀ := Nat.card_le_card_of_surjective _ hsurj
  rw [hcard_cod] at hcard_ge₀
  have hfintype_eq : Fintype.card (MilnorK2Mod K (ℓ ^ m)) =
      Fintype.card (H2 (AbsoluteGaloisGroup K) (TateCupSteinberg.MuTensorTwo K (ℓ ^ m))) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, le_antisymm hcard_le hcard_ge₀,
      hcard_cod]
  exact Fintype.bijective_iff_surjective_and_card _ |>.mpr ⟨hsurj, hfintype_eq⟩

private theorem subsingleton_h2_localUnramified_kummerTensor
    (Kv : Type) [Field Kv] [CharZero Kv] [ValuativeRel Kv] [TopologicalSpace Kv]
    [IsNonarchimedeanLocalField Kv] (ℓ m : ℕ) [hℓ : Fact ℓ.Prime]
    (I_v : Subgroup (AbsoluteGaloisGroup Kv)) [I_v.Normal]
    (hI_v : I_v = (TauCeti.inertiaSubgroup Kv).map
      (absoluteGaloisGroupRestrictEquiv Kv).toMonoidHom) :
    let _ := Iwasawa.ProjectiveGaloisSymbol.instAddCommGroupKummerTensorSquare Kv (ℓ ^ m)
    let _ := Iwasawa.ProjectiveGaloisSymbol.instTopologicalSpaceKummerTensorSquare Kv (ℓ ^ m)
    let _ := Iwasawa.ProjectiveGaloisSymbol.discreteTopology_kummerTensorSquare Kv (ℓ ^ m)
    let _ := Iwasawa.ProjectiveGaloisSymbol.instDistribMulActionKummerTensorSquare Kv (ℓ ^ m)
    let _ := Iwasawa.ProjectiveGaloisSymbol.continuousSMul_kummerTensorSquare Kv (ℓ ^ m)
    Subsingleton (H2 (AbsoluteGaloisGroup Kv ⧸ I_v)
      (FixedPoints.addSubgroup I_v
        (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare Kv (ℓ ^ m)))) := by
  let _ := Iwasawa.ProjectiveGaloisSymbol.instAddCommGroupKummerTensorSquare Kv (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instModuleZModKummerTensorSquare Kv (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instTopologicalSpaceKummerTensorSquare Kv (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.discreteTopology_kummerTensorSquare Kv (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instDistribMulActionKummerTensorSquare Kv (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.continuousSMul_kummerTensorSquare Kv (ℓ ^ m)
  let Mz := FixedPoints.addSubgroup I_v
    (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare Kv (ℓ ^ m))
  have _ : NeZero (ℓ ^ m) := ⟨pow_ne_zero m hℓ.out.ne_zero⟩
  let eZHat : (AbsoluteGaloisGroup Kv ⧸ I_v) ≃ₜ* zHat :=
    (((absoluteGaloisGroupRestrictEquiv Kv).symm.quotientCongr I_v
      (TauCeti.inertiaSubgroup Kv)
      (by
        ext σ
        rw [hI_v]
        simp)).trans
        (quotientInertiaSubgroupEquiv Kv)).trans
      (maximalUnramifiedGaloisGroupEquivZHat Kv (AlgebraicClosure Kv))
  let _ : DistribMulAction zHat Mz :=
    DistribMulAction.compHom Mz eZHat.symm.toMonoidHom
  have _ : ContinuousSMul zHat Mz :=
    { continuous_smul := by
        let actQ : (AbsoluteGaloisGroup Kv ⧸ I_v) × Mz → Mz := fun p ↦ p.1 • p.2
        have hcontQ : Continuous actQ := continuous_smul
        exact hcontQ.comp (eZHat.symm.continuous.prodMap continuous_id) }
  let _ := Iwasawa.CyclotomicTwist.ModPowTateTwist.instAddCommGroup
    (continuousLocalCyclotomicCharacter ℓ Kv) 2 m
  have hfin_mod : Finite (Iwasawa.CyclotomicTwist.ModPowTateTwist
      (continuousLocalCyclotomicCharacter ℓ Kv) 2 m) :=
    Iwasawa.CyclotomicTwist.ModPowTateTwist.instFinite
      (continuousLocalCyclotomicCharacter ℓ Kv) 2 m
  have _ : Finite (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare Kv (ℓ ^ m)) :=
    @Finite.of_equiv _ _ hfin_mod
      (Iwasawa.ProjectiveLimitComparison.modPowTwoEquivKummerTensorSquare ℓ Kv m).toEquiv
  have _ : Finite Mz := Subtype.finite
  have _ : CompactSpace Mz := Finite.compactSpace
  let eH2ZHat :=
    explicitMap2Equiv zHat Mz (AbsoluteGaloisGroup Kv ⧸ I_v) Mz
      eZHat (AddEquiv.refl Mz) continuous_of_discreteTopology continuous_of_discreteTopology
      (fun q x ↦ by
        simp only [AddEquiv.refl_apply]
        change eZHat.symm (eZHat q) • x = q • x
        rw [eZHat.symm_apply_apply])
  have _ : Subsingleton (H2 zHat Mz) := inferInstance
  exact eH2ZHat.symm.toEquiv.subsingleton

private theorem cohomBaseChange_sSupH2ToKummerLevel_eq_zero (F₀ : Type) [Field F₀] [NumberField F₀]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 F₀))}
    (hSℓ : primeDivisorsSet F₀ ℓ ⊆ S)
    {v : HeightOneSpectrum (𝓞 F₀)} (hv : v ∉ S) (m : ℕ)
    (τ : SeparableClosure F₀ →ₐ[F₀] SeparableClosure (v.adicCompletion F₀))
    (y : H2 Gal(↥(sSup (unramifiedGenSet F₀ S))/F₀)
      (Iwasawa.CyclotomicTwist.ModPowTateTwist
        (sSupCyclotomicChar ℓ F₀ S hSℓ) 2 m)) :
    Iwasawa.ProjectiveGaloisSymbol.cohomBaseChange (ℓ ^ m) τ
        (Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀ S hSℓ m y) = 0 := by
  let Kv := v.adicCompletion F₀
  have _ : NeZero (ℓ ^ m) := ⟨pow_ne_zero m hℓ.out.ne_zero⟩
  let _ := Iwasawa.ProjectiveGaloisSymbol.instAddCommGroupKummerTensorSquare F₀ (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instModuleZModKummerTensorSquare F₀ (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instTopologicalSpaceKummerTensorSquare F₀ (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.discreteTopology_kummerTensorSquare F₀ (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instDistribMulActionKummerTensorSquare F₀ (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.continuousSMul_kummerTensorSquare F₀ (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instAddCommGroupKummerTensorSquare Kv (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instTopologicalSpaceKummerTensorSquare Kv (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.discreteTopology_kummerTensorSquare Kv (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instDistribMulActionKummerTensorSquare Kv (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.continuousSMul_kummerTensorSquare Kv (ℓ ^ m)
  let _ := Iwasawa.CyclotomicTwist.ModPowTateTwist.instAddCommGroup
    (sSupCyclotomicChar ℓ F₀ S hSℓ) 2 m
  let _ := Iwasawa.CyclotomicTwist.ModPowTateTwist.instTopologicalSpace
    (sSupCyclotomicChar ℓ F₀ S hSℓ) 2 m
  let _ := Iwasawa.CyclotomicTwist.ModPowTateTwist.instDiscreteTopology
    (sSupCyclotomicChar ℓ F₀ S hSℓ) 2 m
  let _ := Iwasawa.CyclotomicTwist.ModPowTateTwist.instIsTopologicalAddGroup
    (sSupCyclotomicChar ℓ F₀ S hSℓ) 2 m
  let _ := Iwasawa.CyclotomicTwist.ModPowTateTwist.instSMulG
    (sSupCyclotomicChar ℓ F₀ S hSℓ) 2 m
  let _ := Iwasawa.CyclotomicTwist.ModPowTateTwist.instDistribMulActionG
    (sSupCyclotomicChar ℓ F₀ S hSℓ) 2 m
  let _ := Iwasawa.CyclotomicTwist.ModPowTateTwist.instContinuousSMulG
    (sSupCyclotomicChar ℓ F₀ S hSℓ) 2 m
  refine QuotientAddGroup.induction_on y fun c ↦ ?_
  obtain ⟨cK, hcK_eq, hcK_val⟩ :=
    Iwasawa.ProjectiveLimitComparison.exists_rep_sSupH2ToKummerLevel_mk ℓ F₀ S hSℓ m c
  let I_v : Subgroup (AbsoluteGaloisGroup Kv) :=
    (TauCeti.inertiaSubgroup Kv).map (absoluteGaloisGroupRestrictEquiv Kv).toMonoidHom
  have _ : I_v.Normal := Subgroup.Normal.map inferInstance _
    (absoluteGaloisGroupRestrictEquiv Kv).surjective
  let FS := sSup (unramifiedGenSet F₀ S)
  let φ_raw : AbsoluteGaloisGroup Kv →ₜ* Gal(↥FS/F₀) :=
    (Iwasawa.UnramifiedBrauerSandwich.sepToSSupHom F₀ S).comp (absoluteGaloisGroupMap τ)
  have hφ_ker : I_v ≤ φ_raw.toMonoidHom.ker := fun σ hσ ↦ by
    obtain ⟨σ₀, hσ₀, rfl⟩ := Subgroup.mem_map.mp hσ
    exact Iwasawa.KummerBrauerFiniteness.absoluteGaloisGroupMap_inertia_mem_sepSSupKer hv τ hσ₀
  let ψ_hom : (AbsoluteGaloisGroup Kv ⧸ I_v) →* Gal(↥FS/F₀) :=
    QuotientGroup.lift I_v φ_raw.toMonoidHom hφ_ker
  have hψ_cont : Continuous ψ_hom :=
    (QuotientGroup.isQuotientMap_mk I_v).continuous_iff.mpr φ_raw.continuous
  let w₀ : Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare Kv (ℓ ^ m) :=
    Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange (ℓ ^ m) τ
      (Iwasawa.ProjectiveGaloisSymbol.tmul F₀ (ℓ ^ m)
        (Iwasawa.ProjectiveLimitComparison.coherentKummerGen ℓ F₀ m)
        (Iwasawa.ProjectiveLimitComparison.coherentKummerGen ℓ F₀ m))
  have hw₀_fix : w₀ ∈ FixedPoints.addSubgroup I_v
      (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare Kv (ℓ ^ m)) := fun ⟨σ, hσ⟩ ↦ by
    obtain ⟨σ₀, hσ₀, rfl⟩ := Subgroup.mem_map.mp hσ
    have hmem_ker : absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv Kv σ₀) ∈
        Iwasawa.UnramifiedBrauerSandwich.sepSSupKer F₀ S :=
      Iwasawa.KummerBrauerFiniteness.absoluteGaloisGroupMap_inertia_mem_sepSSupKer hv τ hσ₀
    let gF := absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv Kv σ₀)
    let ζc := Iwasawa.ProjectiveLimitComparison.coherentKummerGen ℓ F₀ m
    have hζ_mem : (((ζc.toMul : (SeparableClosure F₀)ˣ) : SeparableClosure F₀) :
        AlgebraicClosure F₀) ∈ FS := by
      refine kummer_unit_mem_sSup_unramifiedGenSet hSℓ m 1 ?_
      have hp := congrArg (fun u : (SeparableClosure F₀)ˣ ↦
        ((u : SeparableClosure F₀) : AlgebraicClosure F₀)) ((mem_rootsOfUnity _ _).mp ζc.toMul.2)
      simpa using hp
    have hg_ζ : gF • ζc = ζc := by
      have h1 : Iwasawa.UnramifiedBrauerSandwich.sepToSSupHom F₀ S gF = 1 := hmem_ker
      rw [Iwasawa.UnramifiedBrauerSandwich.sepToSSupHom_apply] at h1
      have hfix_alg := congrArg (fun α : Gal(↥FS/F₀) ↦ (α ⟨_, hζ_mem⟩).1) h1
      have hcomm := (((absoluteGaloisGroupRestrictEquiv F₀).symm gF :
          Field.absoluteGaloisGroup F₀) : Gal(AlgebraicClosure F₀/F₀)).restrictNormal_commutes
        ↥FS ⟨_, hζ_mem⟩
      have hcoe := absoluteGaloisGroupRestrictEquiv_symm_apply_coe F₀ gF
        ((ζc.toMul : (SeparableClosure F₀)ˣ) : SeparableClosure F₀)
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      apply Subtype.ext
      exact hcoe.symm.trans (hcomm.symm.trans hfix_alg)
    change absoluteGaloisGroupRestrictEquiv Kv σ₀ • w₀ = w₀
    dsimp only [w₀]
    rw [← Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange_smul,
      Iwasawa.ProjectiveGaloisSymbol.smul_tmul, hg_ζ]
  let Mz := FixedPoints.addSubgroup I_v
    (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare Kv (ℓ ^ m))
  let w₀_sub : Mz := ⟨w₀, hw₀_fix⟩
  let fQ : (AbsoluteGaloisGroup Kv ⧸ I_v) × (AbsoluteGaloisGroup Kv ⧸ I_v) → Mz :=
    fun p ↦ (c.1 (ψ_hom p.1, ψ_hom p.2)).val.val • w₀_sub
  have hfQ_cont : Continuous fQ :=
    (continuous_of_discreteTopology
      (f := fun x : Iwasawa.CyclotomicTwist.ModPowTateTwist
        (sSupCyclotomicChar ℓ F₀ S hSℓ) 2 m ↦ x.val.val • w₀_sub)).comp
      ((mem_Z2_iff.mp c.2).1.comp (hψ_cont.prodMap hψ_cont))
  let cBC := cocyclesMap2 (AbsoluteGaloisGroup F₀)
    (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare F₀ (ℓ ^ m))
    (AbsoluteGaloisGroup Kv)
    (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare Kv (ℓ ^ m))
    (absoluteGaloisGroupMap τ)
    (Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange (ℓ ^ m) τ)
    continuous_of_discreteTopology
    (Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange_smul (ℓ ^ m) τ) cK
  have hsSupMk_eq : ∀ g : AbsoluteGaloisGroup F₀,
      sSupMk F₀ S ((absoluteGaloisGroupRestrictEquiv F₀).symm g) =
        Iwasawa.UnramifiedBrauerSandwich.sepToSSupHom F₀ S g := fun g ↦ by
    rw [sSupMk_apply, Iwasawa.UnramifiedBrauerSandwich.sepToSSupHom_apply]
  have hψ_mk : ∀ σ : AbsoluteGaloisGroup Kv,
      ψ_hom (σ : AbsoluteGaloisGroup Kv ⧸ I_v) =
        Iwasawa.UnramifiedBrauerSandwich.sepToSSupHom F₀ S (absoluteGaloisGroupMap τ σ) :=
    fun _ ↦ rfl
  have hzmod_nsmul : ∀ (z : ZMod (ℓ ^ m))
      (t : Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare F₀ (ℓ ^ m)),
      z • t = z.val • t := fun z t ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    exact Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ m)) z.val t
  have hcBC_eval : ∀ σ₁ σ₂ : AbsoluteGaloisGroup Kv,
      cBC.1 (σ₁, σ₂) = (fQ (σ₁, σ₂)).1 := fun σ₁ σ₂ ↦ by
    dsimp only [cBC, fQ, w₀_sub]
    rw [cocyclesMap2_apply, hcK_val, hsSupMk_eq, hsSupMk_eq, hzmod_nsmul, map_nsmul,
      AddSubgroup.coe_nsmul, hψ_mk, hψ_mk]
  have hfQ_Z2 : fQ ∈ Z2 (AbsoluteGaloisGroup Kv ⧸ I_v) Mz := by
    rw [mem_Z2_iff]
    refine ⟨hfQ_cont, fun q₁ q₂ q₃ ↦ ?_⟩
    obtain ⟨σ₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨σ₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    obtain ⟨σ₃, rfl⟩ := QuotientGroup.mk_surjective q₃
    have hq_smul : (((σ₁ : AbsoluteGaloisGroup Kv ⧸ I_v) • fQ (σ₂, σ₃) : Mz) :
        Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare Kv (ℓ ^ m)) =
        σ₁ • (fQ (σ₂, σ₃)).1 := by
      rw [← Subgroup.quotientMkContinuousMonoidHom_apply]
      exact I_v.fixedPoints_subtype_quotientMk_smul σ₁ (fQ (σ₂, σ₃))
    apply Subtype.ext
    rw [AddSubgroup.coe_add, AddSubgroup.coe_add, hq_smul,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← hcBC_eval, ← hcBC_eval, ← hcBC_eval, ← hcBC_eval]
    exact (mem_Z2_iff.mp cBC.2).2 σ₁ σ₂ σ₃
  let cQ : Z2 (AbsoluteGaloisGroup Kv ⧸ I_v) Mz := ⟨fQ, hfQ_Z2⟩
  have hL := explicitMap2_mk (AbsoluteGaloisGroup F₀)
    (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare F₀ (ℓ ^ m))
    (AbsoluteGaloisGroup Kv)
    (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare Kv (ℓ ^ m))
    (absoluteGaloisGroupMap τ)
    (Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange (ℓ ^ m) τ)
    continuous_of_discreteTopology
    (Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange_smul (ℓ ^ m) τ) cK
  have hR := explicitInfl2_mk (AbsoluteGaloisGroup Kv)
    (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare Kv (ℓ ^ m)) I_v cQ
  have hmid : (cBC : H2 (AbsoluteGaloisGroup Kv)
      (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare Kv (ℓ ^ m))) =
      ((cocyclesMap2 (AbsoluteGaloisGroup Kv ⧸ I_v) Mz (AbsoluteGaloisGroup Kv)
        (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare Kv (ℓ ^ m))
        (Subgroup.quotientMkContinuousMonoidHom I_v) Mz.subtype
        (continuous_fixedPoints_addSubgroup_subtype _ _ I_v)
        I_v.fixedPoints_subtype_quotientMk_smul cQ : Z2 _ _) : H2 _ _) := by
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨σ₁, σ₂⟩ ↦ ?_))
    rw [hcBC_eval σ₁ σ₂, cocyclesMap2_apply, Subgroup.quotientMkContinuousMonoidHom_apply,
      Subgroup.quotientMkContinuousMonoidHom_apply, AddSubgroup.subtype_apply]
  have hinfl_eq : Iwasawa.ProjectiveGaloisSymbol.cohomBaseChange (ℓ ^ m) τ
      (cK : H2 (AbsoluteGaloisGroup F₀)
        (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare F₀ (ℓ ^ m))) =
      explicitInfl2 (AbsoluteGaloisGroup Kv)
        (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare Kv (ℓ ^ m)) I_v
        (cQ : H2 (AbsoluteGaloisGroup Kv ⧸ I_v) Mz) :=
    (DFunLike.congr_fun (Iwasawa.ProjectiveGaloisSymbol.cohomBaseChange_def (ℓ ^ m) τ)
      (cK : H2 (AbsoluteGaloisGroup F₀)
        (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare F₀ (ℓ ^ m)))).trans
      (hL.trans (hmid.trans hR.symm))
  have hsubQ := subsingleton_h2_localUnramified_kummerTensor Kv ℓ m I_v rfl
  exact (congrArg (Iwasawa.ProjectiveGaloisSymbol.cohomBaseChange (ℓ ^ m) τ) hcK_eq).trans
    (hinfl_eq.trans
      ((congrArg (explicitInfl2 (AbsoluteGaloisGroup Kv)
          (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare Kv (ℓ ^ m)) I_v)
        (hsubQ.elim (cQ : H2 (AbsoluteGaloisGroup Kv ⧸ I_v) Mz) 0)).trans (map_zero _)))


private theorem exists_notMem_unitResidue_adicCompletion
    (F₀ : Type) [Field F₀] [NumberField F₀]
    (v : HeightOneSpectrum (𝓞 F₀)) {r : 𝓞 F₀} (hr : r ∉ v.asIdeal) :
    ∃ hrF : algebraMap (𝓞 F₀) F₀ r ≠ 0,
      let ur : F₀ˣ := Units.mk0 (algebraMap (𝓞 F₀) F₀ r) hrF
      let urKv : (v.adicCompletion F₀)ˣ :=
        Units.map (algebraMap F₀ (v.adicCompletion F₀)).toMonoidHom ur
      ∃ hurKv : urKv ∈ TauCeti.unitFiltration (v.adicCompletion F₀) 0,
        TateTameCompat.unitResidue (v.adicCompletion F₀) ⟨urKv, hurKv⟩ =
          Units.mapEquiv (v.residueFieldEquivAdicCompletion (K := F₀)).toMulEquiv
            (residueUnitOfNotMem (𝓞 F₀) v hr) := by
  let Kv := v.adicCompletion F₀
  let eResUnits : (𝓞 F₀ ⧸ v.asIdeal)ˣ ≃* 𝓀[Kv]ˣ :=
    Units.mapEquiv (v.residueFieldEquivAdicCompletion (K := F₀)).toMulEquiv
  have hrF : algebraMap (𝓞 F₀) F₀ r ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 F₀) F₀) (IsFractionRing.injective (𝓞 F₀) F₀)).mpr
      fun h0 ↦ hr (h0 ▸ v.asIdeal.zero_mem)
  refine ⟨hrF, ?_⟩
  let ur : F₀ˣ := Units.mk0 (algebraMap (𝓞 F₀) F₀ r) hrF
  let urKv : Kvˣ := Units.map (algebraMap F₀ Kv).toMonoidHom ur
  let rInt : 𝒪[Kv] := ⟨algebraMap (𝓞 F₀) Kv r,
    v.algebraMap_mem_integer_adicCompletion (K := F₀) r⟩
  have hr_val : v.valuation F₀ (algebraMap (𝓞 F₀) F₀ r) = 1 :=
    (v.valuation_of_algebraMap r).trans (v.intValuation_eq_one_iff.mpr hr)
  have hr_isUnit : IsUnit rInt :=
    (TauCeti.isUnit_integer_adicCompletion_iff_valuation_eq_one (𝓞 F₀) v
      (IsScalarTower.algebraMap_apply (𝓞 F₀) F₀ Kv r)).mpr hr_val
  let u₀ := TauCeti.unitFiltrationZeroEquivIntegerUnits.symm hr_isUnit.unit
  have hu₀_val : (u₀ : Kvˣ) = urKv := by
    apply Units.ext
    have h1 := (TauCeti.coe_unitFiltrationZeroEquivIntegerUnits u₀).symm
    rw [MulEquiv.apply_symm_apply, hr_isUnit.unit_spec] at h1
    exact h1.trans (IsScalarTower.algebraMap_apply (𝓞 F₀) F₀ Kv r)
  have hurKv : urKv ∈ TauCeti.unitFiltration Kv 0 := hu₀_val ▸ u₀.2
  refine ⟨hurKv, Units.ext ?_⟩
  have hy : ((hr_isUnit.unit : 𝒪[Kv]) : Kv) = ((⟨urKv, hurKv⟩ :
      TauCeti.unitFiltration Kv 0) : Kvˣ) := by
    rw [hr_isUnit.unit_spec]
    exact IsScalarTower.algebraMap_apply (𝓞 F₀) F₀ Kv r
  rw [TateTameCompat.coe_unitResidue_of_coe_eq ⟨urKv, hurKv⟩ (hr_isUnit.unit : 𝒪[Kv]) hy,
    hr_isUnit.unit_spec]
  have hrhs_coe : ((eResUnits (residueUnitOfNotMem (𝓞 F₀) v hr) : 𝓀[Kv]ˣ) : 𝓀[Kv]) =
      v.residueFieldEquivAdicCompletion (K := F₀) (Ideal.Quotient.mk v.asIdeal r) := by
    change v.residueFieldEquivAdicCompletion (K := F₀)
        ((residueUnitOfNotMem (𝓞 F₀) v hr : (𝓞 F₀ ⧸ v.asIdeal)ˣ) : 𝓞 F₀ ⧸ v.asIdeal) = _
    rw [coe_residueUnitOfNotMem]
  rw [hrhs_coe]
  exact (v.residueFieldEquivAdicCompletion_apply_mk (K := F₀) r).symm

private theorem localTameSymbol_adicCompletion_eq_primeTameSymbol
    (F₀ : Type) [Field F₀] [NumberField F₀]
    (v : HeightOneSpectrum (𝓞 F₀)) [Finite (𝓞 F₀ ⧸ v.asIdeal)] (a b : F₀ˣ) :
    TateTameCompat.localTameSymbol (v.adicCompletion F₀)
      (Units.map (algebraMap F₀ (v.adicCompletion F₀)).toMonoidHom a)
      (Units.map (algebraMap F₀ (v.adicCompletion F₀)).toMonoidHom b) =
    Units.mapEquiv (v.residueFieldEquivAdicCompletion (K := F₀)).toMulEquiv
      (primeTameSymbol (𝓞 F₀) F₀ v a b) := by
  let Kv := v.adicCompletion F₀
  let eResUnits : (𝓞 F₀ ⧸ v.asIdeal)ˣ ≃* 𝓀[Kv]ˣ :=
    Units.mapEquiv (v.residueFieldEquivAdicCompletion (K := F₀)).toMulEquiv
  have hrhs_prime := local_tame_milnor F₀ v
  obtain ⟨ϖ, hϖ⟩ := v.intValuation_exists_uniformizer
  have hϖ0 : ϖ ≠ 0 := fun h0 ↦
    WithZero.coe_ne_zero ((Valuation.map_zero v.intValuation ▸ h0 ▸ hϖ).symm)
  have hϖF : algebraMap (𝓞 F₀) F₀ ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 F₀) F₀) (IsFractionRing.injective (𝓞 F₀) F₀)).mpr hϖ0
  let πF : F₀ˣ := Units.mk0 (algebraMap (𝓞 F₀) F₀ ϖ) hϖF
  let πKv : Kvˣ := Units.map (algebraMap F₀ Kv).toMonoidHom πF
  have hπKv_unif : TauCeti.IsUniformizer Kv πKv := by
    rw [v.isUniformizer_iff_valued_eq_exp_neg_one (K := F₀)]
    exact (v.valuedAdicCompletion_eq_valuation' (algebraMap (𝓞 F₀) F₀ ϖ)).trans
      ((v.valuation_of_algebraMap ϖ).trans hϖ)
  have hnot_unit := fun {r : 𝓞 F₀} (hr : r ∉ v.asIdeal) ↦
    exists_notMem_unitResidue_adicCompletion F₀ v hr
  let fL_right : F₀ˣ → (F₀ˣ →* 𝓀[Kv]ˣ) := fun c ↦
    { toFun := fun d ↦ TateTameCompat.localTameSymbol Kv
        (Units.map (algebraMap F₀ Kv).toMonoidHom c)
        (Units.map (algebraMap F₀ Kv).toMonoidHom d)
      map_one' := by rw [map_one, TateTameCompat.localTameSymbol_one_right]
      map_mul' := fun d₁ d₂ ↦ by rw [map_mul, TateTameCompat.localTameSymbol_mul_right] }
  let fR_right : F₀ˣ → (F₀ˣ →* 𝓀[Kv]ˣ) := fun c ↦
    { toFun := fun d ↦ eResUnits (algebraicK2LocalTameHom (𝓞 F₀) F₀ v
        (Additive.ofMul (Algebra.KTheory.milnorSym c d))).toMul
      map_one' := by
        rw [Algebra.KTheory.milnorSym_one_right, ofMul_one, map_zero, toMul_zero, map_one]
      map_mul' := fun d₁ d₂ ↦ by
        rw [Algebra.KTheory.milnorSym_mul_right, ofMul_mul, map_add, toMul_add, map_mul] }
  have hgen_uu : ∀ {r s : 𝓞 F₀} (hr : r ∉ v.asIdeal) (hs : s ∉ v.asIdeal),
      fL_right (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) (hnot_unit hr).1)
               (Units.mk0 (algebraMap (𝓞 F₀) F₀ s) (hnot_unit hs).1) =
      fR_right (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) (hnot_unit hr).1)
               (Units.mk0 (algebraMap (𝓞 F₀) F₀ s) (hnot_unit hs).1) := fun {r s} hr hs ↦ by
    obtain ⟨_, hurKv, _⟩ := hnot_unit hr
    obtain ⟨_, husKv, _⟩ := hnot_unit hs
    have hvr : v.valuation F₀ (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) (hnot_unit hr).1 : F₀) = 1 :=
      (v.valuation_of_algebraMap r).trans (v.intValuation_eq_one_iff.mpr hr)
    have hvs : v.valuation F₀ (Units.mk0 (algebraMap (𝓞 F₀) F₀ s) (hnot_unit hs).1 : F₀) = 1 :=
      (v.valuation_of_algebraMap s).trans (v.intValuation_eq_one_iff.mpr hs)
    have hl : fL_right (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) (hnot_unit hr).1)
        (Units.mk0 (algebraMap (𝓞 F₀) F₀ s) (hnot_unit hs).1) = 1 :=
      TateTameCompat.localTameSymbol_eq_one_of_mem_unitFiltration_zero hurKv husKv
    have hr0 : fR_right (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) (hnot_unit hr).1)
        (Units.mk0 (algebraMap (𝓞 F₀) F₀ s) (hnot_unit hs).1) = 1 := by
      change eResUnits (algebraicK2LocalTameHom (𝓞 F₀) F₀ v _).toMul = 1
      rw [algebraicK2LocalTameHom_eq_symm_heightOneTameHom,
        algebraicK2FieldAddEquivMilnor_milnorSym,
        DedekindBoundary.heightOneTameHom_eq_zero_of_valuation_eq_one (𝓞 F₀) F₀ v
          hvr hvs,
        map_zero, toMul_zero, map_one]
    exact hl.trans hr0.symm
  have hgen_up : ∀ {r : 𝓞 F₀} (hr : r ∉ v.asIdeal),
      fL_right (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) (hnot_unit hr).1) πF =
      fR_right (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) (hnot_unit hr).1) πF := fun {r} hr ↦ by
    obtain ⟨hrF, hurKv, hres_eq⟩ := hnot_unit hr
    have hl : fL_right (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) hrF) πF =
        eResUnits (residueUnitOfNotMem (𝓞 F₀) v hr) :=
      (TateTameCompat.localTameSymbol_unit_uniformizer hurKv hπKv_unif).trans hres_eq
    have hr1 : fR_right (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) hrF) πF =
        eResUnits (residueUnitOfNotMem (𝓞 F₀) v hr) := by
      change eResUnits (algebraicK2LocalTameHom (𝓞 F₀) F₀ v _).toMul = _
      rw [hrhs_prime, primeTameSymbol_notMem_uniformizer (𝓞 F₀) F₀ v hr hϖ hrF hϖF]
    exact hl.trans hr1.symm
  have hgen_pu : ∀ {r : 𝓞 F₀} (hr : r ∉ v.asIdeal),
      fL_right πF (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) (hnot_unit hr).1) =
      fR_right πF (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) (hnot_unit hr).1) := fun {r} hr ↦ by
    obtain ⟨hrF, hurKv, hres_eq⟩ := hnot_unit hr
    have hl : fL_right πF (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) hrF) =
        (eResUnits (residueUnitOfNotMem (𝓞 F₀) v hr))⁻¹ := by
      change TateTameCompat.localTameSymbol Kv πKv _ = _
      rw [TateTameCompat.localTameSymbol_uniformizer_unit hπKv_unif hurKv, hres_eq]
    have hr1 : fR_right πF (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) hrF) =
        (eResUnits (residueUnitOfNotMem (𝓞 F₀) v hr))⁻¹ := by
      have hswap : Algebra.KTheory.milnorSym πF (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) hrF) =
          (Algebra.KTheory.milnorSym (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) hrF) πF)⁻¹ := by
        apply Additive.ofMul.injective
        apply (algebraicK2EquivMilnorK2 F₀).injective
        rw [ofMul_inv, map_neg, algebraicK2EquivMilnorK2_milnorSym,
          algebraicK2EquivMilnorK2_milnorSym, MilnorK2.symbol_swap]
      change eResUnits (algebraicK2LocalTameHom (𝓞 F₀) F₀ v
        (Additive.ofMul (Algebra.KTheory.milnorSym πF _))).toMul = _
      rw [hswap, ofMul_inv, map_neg, toMul_neg, map_inv]
      exact congrArg Inv.inv (by
        rw [hrhs_prime, primeTameSymbol_notMem_uniformizer (𝓞 F₀) F₀ v hr hϖ hrF hϖF])
    exact hl.trans hr1.symm
  have hgen_pp : fL_right πF πF = fR_right πF πF := by
    have hneg1_not : (-1 : 𝓞 F₀) ∉ v.asIdeal := fun hmem ↦
      v.isPrime.one_notMem (by simpa using v.asIdeal.neg_mem hmem)
    have hneg1_eq : Units.mk0 (algebraMap (𝓞 F₀) F₀ (-1 : 𝓞 F₀)) (hnot_unit hneg1_not).1 =
        (-1 : F₀ˣ) := Units.ext (by simp)
    have hl : fL_right πF πF = fL_right (-1 : F₀ˣ) πF := by
      change TateTameCompat.localTameSymbol Kv πKv πKv =
        TateTameCompat.localTameSymbol Kv (Units.map (algebraMap F₀ Kv).toMonoidHom (-1)) πKv
      obtain ⟨_, hunegKv, hres_neg⟩ := hnot_unit hneg1_not
      have hmap_neg : Units.map (algebraMap F₀ Kv).toMonoidHom
          (Units.mk0 (algebraMap (𝓞 F₀) F₀ (-1 : 𝓞 F₀)) (hnot_unit hneg1_not).1) =
          Units.map (algebraMap F₀ Kv).toMonoidHom (-1 : F₀ˣ) := congrArg _ hneg1_eq
      rw [← hmap_neg, TateTameCompat.localTameSymbol_unit_uniformizer hunegKv hπKv_unif,
        TateTameCompat.localTameSymbol_uniformizer_self hπKv_unif, hres_neg]
      apply Units.ext
      change (-1 : 𝓀[Kv]) = v.residueFieldEquivAdicCompletion (K := F₀)
        ((residueUnitOfNotMem (𝓞 F₀) v hneg1_not : (𝓞 F₀ ⧸ v.asIdeal)ˣ) : 𝓞 F₀ ⧸ v.asIdeal)
      rw [coe_residueUnitOfNotMem, map_neg, map_one, map_neg, map_one]
    have hr1 : fR_right πF πF = fR_right (-1 : F₀ˣ) πF := by
      have hself : Algebra.KTheory.milnorSym πF πF =
          Algebra.KTheory.milnorSym (-1 : F₀ˣ) πF := by
        apply Additive.ofMul.injective
        apply (algebraicK2EquivMilnorK2 F₀).injective
        rw [algebraicK2EquivMilnorK2_milnorSym, algebraicK2EquivMilnorK2_milnorSym,
          MilnorK2.symbol_self_eq_symbol_neg_one_left]
      change eResUnits (algebraicK2LocalTameHom (𝓞 F₀) F₀ v
          (Additive.ofMul (Algebra.KTheory.milnorSym πF πF))).toMul = _
      rw [hself]
      rfl
    rw [hl, hr1, ← hneg1_eq]
    exact hgen_up hneg1_not
  have hf_right : ∀ {r : 𝓞 F₀} (hr : r ∉ v.asIdeal) (d : F₀ˣ),
      fL_right (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) (hnot_unit hr).1) d =
      fR_right (Units.mk0 (algebraMap (𝓞 F₀) F₀ r) (hnot_unit hr).1) d := fun {r} hr d ↦ by
    obtain ⟨r₂, s₂, hr₂, hs₂, k₂, rfl⟩ := dvr_unit_decomp F₀ v hϖ hϖF d
    rw [map_mul, map_mul, map_inv, map_zpow, map_mul, map_mul, map_inv, map_zpow,
      hgen_uu hr hr₂, hgen_uu hr hs₂, hgen_up hr]
  have hf_pi : ∀ d : F₀ˣ, fL_right πF d = fR_right πF d := fun d ↦ by
    obtain ⟨r₂, s₂, hr₂, hs₂, k₂, rfl⟩ := dvr_unit_decomp F₀ v hϖ hϖF d
    rw [map_mul, map_mul, map_inv, map_zpow, map_mul, map_mul, map_inv, map_zpow,
      hgen_pu hr₂, hgen_pu hs₂, hgen_pp]
  let fL_left : F₀ˣ →* 𝓀[Kv]ˣ :=
    { toFun := fun c ↦ fL_right c b
      map_one' := by
        change TateTameCompat.localTameSymbol Kv (Units.map (algebraMap F₀ Kv).toMonoidHom 1) _ = 1
        rw [map_one, TateTameCompat.localTameSymbol_one_left]
      map_mul' := fun c₁ c₂ ↦ by
        change TateTameCompat.localTameSymbol Kv
          (Units.map (algebraMap F₀ Kv).toMonoidHom (c₁ * c₂)) _ = _
        rw [map_mul, TateTameCompat.localTameSymbol_mul_left]
        rfl }
  let fR_left : F₀ˣ →* 𝓀[Kv]ˣ :=
    { toFun := fun c ↦ fR_right c b
      map_one' := by
        change eResUnits (algebraicK2LocalTameHom (𝓞 F₀) F₀ v
          (Additive.ofMul (Algebra.KTheory.milnorSym 1 b))).toMul = 1
        rw [Algebra.KTheory.milnorSym_one_left, ofMul_one, map_zero, toMul_zero, map_one]
      map_mul' := fun c₁ c₂ ↦ by
        change eResUnits (algebraicK2LocalTameHom (𝓞 F₀) F₀ v
          (Additive.ofMul (Algebra.KTheory.milnorSym (c₁ * c₂) b))).toMul = _
        rw [Algebra.KTheory.milnorSym_mul_left, ofMul_mul, map_add, toMul_add, map_mul]
        rfl }
  obtain ⟨r₁, s₁, hr₁, hs₁, k₁, rfl⟩ := dvr_unit_decomp F₀ v hϖ hϖF a
  have heq : fL_left (Units.mk0 (algebraMap (𝓞 F₀) F₀ r₁) (hnot_unit hr₁).1 *
      (Units.mk0 (algebraMap (𝓞 F₀) F₀ s₁) (hnot_unit hs₁).1)⁻¹ * πF ^ k₁) =
    fR_left (Units.mk0 (algebraMap (𝓞 F₀) F₀ r₁) (hnot_unit hr₁).1 *
      (Units.mk0 (algebraMap (𝓞 F₀) F₀ s₁) (hnot_unit hs₁).1)⁻¹ * πF ^ k₁) := by
    rw [map_mul, map_mul, map_inv, map_zpow, map_mul, map_mul, map_inv, map_zpow]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (hf_right hr₁ b)
      (congrArg Inv.inv (hf_right hs₁ b))) (congrArg (· ^ k₁) (hf_pi b))
  exact heq.trans (congrArg eResUnits (hrhs_prime _ b))

private theorem localMilnorTameSymbol_eq_localTameHom (F₀ : Type) [Field F₀] [NumberField F₀]
    (v : HeightOneSpectrum (𝓞 F₀)) [Finite (𝓞 F₀ ⧸ v.asIdeal)]
    (z : Additive (AlgebraicK2 F₀)) :
    TateGaloisSymbol.localMilnorTameSymbol (v.adicCompletion F₀)
      (Multiplicative.ofAdd (algebraicK2EquivMilnorK2 (v.adicCompletion F₀)
        (MonoidHom.toAdditive (AlgebraicK2.map (algebraMap F₀ (v.adicCompletion F₀))) z))) =
    Units.mapEquiv (v.residueFieldEquivAdicCompletion (K := F₀)).toMulEquiv
      (algebraicK2LocalTameHom (𝓞 F₀) F₀ v z).toMul := by
  let Kv := v.adicCompletion F₀
  let eResUnits : (𝓞 F₀ ⧸ v.asIdeal)ˣ ≃* 𝓀[Kv]ˣ :=
    Units.mapEquiv (v.residueFieldEquivAdicCompletion (K := F₀)).toMulEquiv
  let mapK2 : Additive (AlgebraicK2 F₀) →+ Additive (AlgebraicK2 Kv) :=
    MonoidHom.toAdditive (AlgebraicK2.map (algebraMap F₀ Kv))
  let lhsHom : Additive (AlgebraicK2 F₀) →+ Additive 𝓀[Kv]ˣ :=
    { toFun := fun w ↦ Additive.ofMul (TateGaloisSymbol.localMilnorTameSymbol Kv
        (Multiplicative.ofAdd (algebraicK2EquivMilnorK2 Kv (mapK2 w))))
      map_zero' := by rw [map_zero, map_zero, ofAdd_zero, map_one, ofMul_one]
      map_add' := fun a b ↦ by rw [map_add, map_add, ofAdd_add, map_mul, ofMul_mul] }
  let rhsHom : Additive (AlgebraicK2 F₀) →+ Additive 𝓀[Kv]ˣ :=
    { toFun := fun w ↦ Additive.ofMul (eResUnits (algebraicK2LocalTameHom (𝓞 F₀) F₀ v w).toMul)
      map_zero' := by rw [map_zero, toMul_zero, map_one, ofMul_one]
      map_add' := fun a b ↦ by rw [map_add, toMul_add, map_mul, ofMul_mul] }
  suffices hEq : lhsHom = rhsHom from congrArg Additive.toMul (DFunLike.congr_fun hEq z)
  refine additiveAlgebraicK2_hom_ext fun a b ↦ Additive.toMul.injective ?_
  change TateGaloisSymbol.localMilnorTameSymbol Kv
      (Multiplicative.ofAdd (algebraicK2EquivMilnorK2 Kv
        (Additive.ofMul (AlgebraicK2.map (algebraMap F₀ Kv)
          (Algebra.KTheory.milnorSym a b))))) =
    eResUnits (algebraicK2LocalTameHom (𝓞 F₀) F₀ v
      (Additive.ofMul (Algebra.KTheory.milnorSym a b))).toMul
  rw [Algebra.KTheory.milnorSym_map, algebraicK2EquivMilnorK2_milnorSym,
    TateGaloisSymbol.localMilnorTameSymbol_symbol,
    local_tame_milnor F₀ v a b]
  exact localTameSymbol_adicCompletion_eq_primeTameSymbol F₀ v a b


/-- **Odd-Prime Unramified Local Tame Power Divisibility**: at any finite place `v ∉ S` outside
`primeDivisorsSet F₀ ℓ` whose residue unit group has order divisible by `ℓ ^ m` (`1 ≤ m`, `ℓ ≠ 2`),
every `x : Additive (AlgebraicK2 F₀)` whose mod-`ℓ^m` Galois symbol comes from the
`S`-unramified cohomology group has `algebraicK2LocalTameHom (𝓞 F₀) F₀ v x` lying in the `ℓ^m`-th
power subgroup of `(𝓞 F₀ ⧸ v.asIdeal)ˣ` (`\label{thm:sc-ltp-local-pow}`). -/
theorem local_tame_pow (F₀ : Type) [Field F₀] [NumberField F₀]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ_odd : ℓ ≠ 2) {S : Set (HeightOneSpectrum (𝓞 F₀))}
    (hSℓ : primeDivisorsSet F₀ ℓ ⊆ S) {v : HeightOneSpectrum (𝓞 F₀)} (hv : v ∉ S)
    {m : ℕ} (hm_pos : 1 ≤ m) (hdvd : ℓ ^ m ∣ Nat.card (𝓞 F₀ ⧸ v.asIdeal)ˣ)
    (hmF : IsUnit ((ℓ ^ m : ℕ) : F₀)) (x : Additive (AlgebraicK2 F₀))
    (y : H2 Gal(↥(sSup (unramifiedGenSet F₀ S))/F₀)
      (Iwasawa.CyclotomicTwist.ModPowTateTwist
        (sSupCyclotomicChar ℓ F₀ S hSℓ) 2 m))
    (hxy : algebraicK2GaloisSymbolUnmod F₀ (ℓ ^ m) hmF x =
      Iwasawa.ProjectiveLimitComparison.sSupH2ToKummerLevel ℓ F₀ S hSℓ m y) :
    (algebraicK2LocalTameHom (𝓞 F₀) F₀ v x).toMul ∈
      TauCeti.powerSubgroup (𝓞 F₀ ⧸ v.asIdeal)ˣ (ℓ ^ m) := by
  let Kv := v.adicCompletion F₀
  have _ : NeZero (ℓ ^ m) := ⟨pow_ne_zero m hℓ.out.ne_zero⟩
  let _ := Iwasawa.ProjectiveGaloisSymbol.instAddCommGroupKummerTensorSquare F₀ (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instModuleZModKummerTensorSquare F₀ (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instTopologicalSpaceKummerTensorSquare F₀ (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.discreteTopology_kummerTensorSquare F₀ (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instDistribMulActionKummerTensorSquare F₀ (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.continuousSMul_kummerTensorSquare F₀ (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instAddCommGroupKummerTensorSquare Kv (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instTopologicalSpaceKummerTensorSquare Kv (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.discreteTopology_kummerTensorSquare Kv (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.instDistribMulActionKummerTensorSquare Kv (ℓ ^ m)
  let _ := Iwasawa.ProjectiveGaloisSymbol.continuousSMul_kummerTensorSquare Kv (ℓ ^ m)
  have _ : Finite (𝓞 F₀ ⧸ v.asIdeal) := MinkowskiReduction.finite_quotient_asIdeal F₀ v
  have hchar : ringChar 𝓀[Kv] ≠ ℓ := fun heq ↦ hv <| hSℓ <| by
    rw [mem_primeDivisorsSet_iff, ← Ideal.Quotient.eq_zero_iff_mem]
    apply (v.residueFieldEquivAdicCompletion (K := F₀)).injective
    rw [map_natCast (Ideal.Quotient.mk v.asIdeal) ℓ,
      map_natCast (v.residueFieldEquivAdicCompletion (K := F₀)) ℓ, map_zero]
    have _ : CharP 𝓀[Kv] ℓ := heq ▸ ringChar.charP 𝓀[Kv]
    exact CharP.cast_eq_zero 𝓀[Kv] ℓ
  let eResUnits : (𝓞 F₀ ⧸ v.asIdeal)ˣ ≃* 𝓀[Kv]ˣ :=
    Units.mapEquiv (v.residueFieldEquivAdicCompletion (K := F₀)).toMulEquiv
  have hdvd_Kv : ℓ ^ m ∣ Nat.card 𝓀[Kv]ˣ := by
    rw [← Nat.card_congr eResUnits.toEquiv]
    exact hdvd
  let τ : SeparableClosure F₀ →ₐ[F₀] SeparableClosure Kv := IsSepClosed.lift
  have hmKv : IsUnit ((ℓ ^ m : ℕ) : Kv) := by simpa using hmF.map (algebraMap F₀ Kv)
  let mapK2 : Additive (AlgebraicK2 F₀) →+ Additive (AlgebraicK2 Kv) :=
    MonoidHom.toAdditive (AlgebraicK2.map (algebraMap F₀ Kv))
  have hbc_k2 : (Iwasawa.ProjectiveGaloisSymbol.cohomBaseChange (ℓ ^ m) τ).comp
        (algebraicK2GaloisSymbolUnmod F₀ (ℓ ^ m) hmF) =
      (algebraicK2GaloisSymbolUnmod Kv (ℓ ^ m) hmKv).comp mapK2 := by
    refine additiveAlgebraicK2_hom_ext fun a b ↦ ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, algebraicK2GaloisSymbolUnmod_milnorSym]
    have hmap_sym : mapK2 (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
        Additive.ofMul (Algebra.KTheory.milnorSym
          (Units.map (algebraMap F₀ Kv).toMonoidHom a)
          (Units.map (algebraMap F₀ Kv).toMonoidHom b)) := by
      change Additive.ofMul (AlgebraicK2.map (algebraMap F₀ Kv)
        (Algebra.KTheory.milnorSym a b)) = _
      rw [Algebra.KTheory.milnorSym_map]
    rw [hmap_sym, algebraicK2GaloisSymbolUnmod_milnorSym,
      ← Iwasawa.ProjectiveGaloisSymbol.galoisSymbolUnmod_symbol₂,
      Iwasawa.ProjectiveGaloisSymbol.galoisSymbolUnmod_baseChange (ℓ ^ m) hmF τ,
      MilnorKTheory.MilnorKGroup.map_symbol₂,
      Iwasawa.ProjectiveGaloisSymbol.galoisSymbolUnmod_symbol₂]
    rfl
  have hloc_sym0 : algebraicK2GaloisSymbolUnmod Kv (ℓ ^ m) hmKv (mapK2 x) = 0 := by
    have h1 := DFunLike.congr_fun hbc_k2 x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hxy,
      cohomBaseChange_sSupH2ToKummerLevel_eq_zero F₀ hSℓ hv m τ y] at h1
    exact h1.symm
  let qKv : QuotSMulTop ((ℓ ^ m : ℕ) : ℤ) (Additive (AlgebraicK2 Kv)) :=
    Submodule.Quotient.mk (mapK2 x)
  have hmod0 : algebraicK2ModGaloisSymbol Kv (ℓ ^ m) hmKv qKv = 0 :=
    (algebraicK2ModGaloisSymbol_mk Kv (ℓ ^ m) hmKv (mapK2 x)).trans hloc_sym0
  have hgal_bij := bijective_local_galoisSymbol_oddPrime Kv hℓ_odd hchar hm_pos hdvd_Kv hmKv
  have hmil0 : algebraicK2ModEquivMilnorK2Mod Kv (ℓ ^ m) qKv = 0 := by
    apply hgal_bij.1
    rw [(TateGaloisSymbol.galoisSymbol Kv (ℓ ^ m) hmKv).map_zero]
    apply (muTensorTwoH2EquivKummerTensorSquare Kv (ℓ ^ m)).injective
    rw [(muTensorTwoH2EquivKummerTensorSquare Kv (ℓ ^ m)).map_zero,
      muTensorTwoH2Equiv_galoisSymbol, hmod0]
  have htame_k2 : TateGaloisSymbol.localMilnorTameMod Kv (ℓ ^ m)
      (MilnorK2Mod.mk Kv (ℓ ^ m) (algebraicK2EquivMilnorK2 Kv (mapK2 x))) = 0 := by
    change TateGaloisSymbol.localMilnorTameMod Kv (ℓ ^ m)
      (algebraicK2ModEquivMilnorK2Mod Kv (ℓ ^ m) qKv) = 0
    rw [hmil0, map_zero]
  have hquot_one : (QuotientGroup.mk
      (TateGaloisSymbol.localMilnorTameSymbol Kv
        (Multiplicative.ofAdd (algebraicK2EquivMilnorK2 Kv (mapK2 x)))) :
      𝓀[Kv]ˣ ⧸ TauCeti.powerSubgroup 𝓀[Kv]ˣ (ℓ ^ m)) = 1 := by
    rw [← TateGaloisSymbol.toMul_localMilnorTameMod_mk, htame_k2, toMul_zero]
  have hmem_Kv : TateGaloisSymbol.localMilnorTameSymbol Kv
      (Multiplicative.ofAdd (algebraicK2EquivMilnorK2 Kv (mapK2 x))) ∈
      TauCeti.powerSubgroup 𝓀[Kv]ˣ (ℓ ^ m) :=
    (QuotientGroup.eq_one_iff _).mp hquot_one
  rw [localMilnorTameSymbol_eq_localTameHom F₀ v x] at hmem_Kv
  obtain ⟨u, hu⟩ := (TauCeti.mem_powerSubgroup_iff (ℓ ^ m)).mp hmem_Kv
  refine (TauCeti.mem_powerSubgroup_iff (ℓ ^ m)).mpr ⟨eResUnits.symm u, ?_⟩
  apply eResUnits.injective
  rw [map_pow, MulEquiv.apply_symm_apply, hu]


/-- **Bass–Tate–Minkowski–Thue Surjectivity of `algebraicK2STameBoundary`**: whenever
`bassTatePrimeBound F₀ ≤ M`, the `S`-tame boundary map outside `primeNormFinset F₀ M` is
surjective (`\label{thm:sc-ltp-norm-boundary}`). -/
theorem surjective_norm_boundary (F₀ : Type) [Field F₀] [NumberField F₀]
    {M : ℕ} (hM : Iwasawa.bassTatePrimeBound F₀ ≤ M) :
    Function.Surjective
      (algebraicK2STameBoundary (𝓞 F₀) F₀
        (Iwasawa.primeNormFinset F₀ M : Set (HeightOneSpectrum (𝓞 F₀)))) := by
  classical
  let S : Set (HeightOneSpectrum (𝓞 F₀)) :=
    (Iwasawa.primeNormFinset F₀ M : Set (HeightOneSpectrum (𝓞 F₀)))
  let A : {w : HeightOneSpectrum (𝓞 F₀) // w ∉ S} → Type :=
    fun w ↦ Additive (𝓞 F₀ ⧸ w.1.asIdeal)ˣ
  let dS := algebraicK2STameBoundary (𝓞 F₀) F₀ S
  have hresEquiv : ∀ (v : HeightOneSpectrum (𝓞 F₀))
      (r : IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)),
      (LocalizationInvariance.quotientEquivResidueField (𝓞 F₀) v).symm r =
        primeResidueRingEquiv (𝓞 F₀) v r := fun v r ↦ by
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl c
    have hb_mk : Ideal.Quotient.mk v.asIdeal (b : 𝓞 F₀) ≠ 0 :=
      fun h0 ↦ b.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hmul : IsLocalization.mk' (Localization.AtPrime v.asIdeal) a b *
        algebraMap (𝓞 F₀) (Localization.AtPrime v.asIdeal) (b : 𝓞 F₀) =
        algebraMap (𝓞 F₀) (Localization.AtPrime v.asIdeal) a :=
      (mul_comm _ _).trans (IsLocalization.mk'_spec' _ a b)
    let φ₁ := (LocalizationInvariance.quotientEquivResidueField (𝓞 F₀) v).symm
    let φ₂ := primeResidueRingEquiv (𝓞 F₀) v
    have hφ₁_alg : ∀ x : 𝓞 F₀,
        φ₁ (IsLocalRing.residue (Localization.AtPrime v.asIdeal) (algebraMap _ _ x)) =
          Ideal.Quotient.mk v.asIdeal x := fun x ↦ by
      apply (LocalizationInvariance.quotientEquivResidueField (𝓞 F₀) v).injective
      rw [RingEquiv.apply_symm_apply,
        LocalizationInvariance.quotientEquivResidueField_apply]
      rfl
    have hφ₂_alg : ∀ x : 𝓞 F₀,
        φ₂ (IsLocalRing.residue (Localization.AtPrime v.asIdeal) (algebraMap _ _ x)) =
          Ideal.Quotient.mk v.asIdeal x :=
      primeResidueRingEquiv_residue_algebraMap (𝓞 F₀) v
    have h1 := congrArg (fun z ↦ φ₁ (IsLocalRing.residue _ z)) hmul
    rw [map_mul, map_mul, hφ₁_alg (b : 𝓞 F₀), hφ₁_alg a] at h1
    have h2 := congrArg (fun z ↦ φ₂ (IsLocalRing.residue _ z)) hmul
    rw [map_mul, map_mul, hφ₂_alg (b : 𝓞 F₀), hφ₂_alg a] at h2
    exact mul_right_cancel₀ hb_mk (h1.trans h2.symm)
  have hsingle : ∀ (n : ℕ) (v : HeightOneSpectrum (𝓞 F₀)) (hv : v ∉ S),
      v.asIdeal.absNorm = n → ∀ u : (𝓞 F₀ ⧸ v.asIdeal)ˣ,
      DirectSum.of A ⟨v, hv⟩ (Additive.ofMul u) ∈ dS.range := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv hvn u
      have hvM : M < v.asIdeal.absNorm := by
        by_contra hle
        exact hv (Finset.mem_coe.mpr (Iwasawa.mem_primeNormFinset_iff.mpr (not_lt.mp hle)))
      have hvB : Iwasawa.bassTatePrimeBound F₀ < v.asIdeal.absNorm := lt_of_le_of_lt hM hvM
      obtain ⟨β, hβ0, hvβ, hcofβ⟩ := Iwasawa.exists_minkowski_prime_uniformizer F₀ v hvB
      obtain ⟨x, y, _, hx_not, hy_not, hcong, _, _, hNx, hNy⟩ :=
        Iwasawa.exists_thue_sqrtNorm_pair F₀ v hvB u
      have hx0 : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ v.asIdeal.zero_mem)
      have hy0 : y ≠ 0 := fun h0 ↦ hy_not (h0 ▸ v.asIdeal.zero_mem)
      have hxF0 : algebraMap (𝓞 F₀) F₀ x ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₀) F₀)).mpr hx0
      have hyF0 : algebraMap (𝓞 F₀) F₀ y ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₀) F₀)).mpr hy0
      have hβF0 : algebraMap (𝓞 F₀) F₀ β ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₀) F₀)).mpr hβ0
      let ux : F₀ˣ := Units.mk0 (algebraMap (𝓞 F₀) F₀ x) hxF0
      let uy : F₀ˣ := Units.mk0 (algebraMap (𝓞 F₀) F₀ y) hyF0
      let uβ : F₀ˣ := Units.mk0 (algebraMap (𝓞 F₀) F₀ β) hβF0
      let ξ : Additive (AlgebraicK2 F₀) :=
        Additive.ofMul (Algebra.KTheory.milnorSym (ux * uy⁻¹) uβ)
      have hξ_v : algebraicK2LocalTameHom (𝓞 F₀) F₀ v ξ = Additive.ofMul u := by
        rw [algebraicK2LocalTameHom_eq_symm_heightOneTameHom,
          algebraicK2FieldAddEquivMilnor_milnorSym,
          DedekindBoundary.heightOneTameHom_milnorSymbolTwo]
        have hu_eq : (quotientUnitsEquivDvrResidueUnits (𝓞 F₀) v).symm
            (Additive.ofMul (TauCeti.tameSymbol (Localization.AtPrime v.asIdeal) F₀
              (ux * uy⁻¹) uβ)) =
            Additive.ofMul (primeTameSymbol (𝓞 F₀) F₀ v (ux * uy⁻¹) uβ) := by
          apply Additive.toMul.injective
          apply Units.ext
          rw [toMul_ofMul, primeTameSymbol_def, coe_primeResidueUnitsEquiv]
          exact hresEquiv v _
        rw [hu_eq, primeTameSymbol_mul_left, primeTameSymbol_inv_left,
          primeTameSymbol_notMem_uniformizer (𝓞 F₀) F₀ v hx_not hvβ hxF0 hβF0,
          primeTameSymbol_notMem_uniformizer (𝓞 F₀) F₀ v hy_not hvβ hyF0 hβF0]
        apply Additive.toMul.injective
        apply Units.ext
        rw [toMul_ofMul, toMul_ofMul, Units.val_mul, coe_residueUnitOfNotMem, hcong, mul_assoc]
        have hy_inv : Ideal.Quotient.mk v.asIdeal y *
            (((residueUnitOfNotMem (𝓞 F₀) v hy_not)⁻¹ :
              (𝓞 F₀ ⧸ v.asIdeal)ˣ) : 𝓞 F₀ ⧸ v.asIdeal) = 1 := by
          rw [← coe_residueUnitOfNotMem (𝓞 F₀) v hy_not, ← Units.val_mul,
            mul_inv_cancel, Units.val_one]
        rw [hy_inv, mul_one]
      let rem := dS ξ - DirectSum.of A ⟨v, hv⟩ (Additive.ofMul u)
      have hrem_range : rem ∈ dS.range := by
        have hrem_eq : rem = ∑ w ∈ rem.support, DirectSum.of A w (rem w) :=
          (DFinsupp.sum_single (f := rem)).symm
        rw [hrem_eq]
        refine AddSubgroup.sum_mem dS.range fun w hw_supp ↦ ?_
        have hrem_w_ne : rem w ≠ 0 := DFinsupp.mem_support_iff.mp hw_supp
        have hwv : w.1 ≠ v := fun heq ↦ hrem_w_ne <| by
          have hw_eq : w = ⟨v, hv⟩ := Subtype.ext heq
          rw [hw_eq, DFinsupp.sub_apply, algebraicK2STameBoundary_apply, DirectSum.of_eq_same,
            hξ_v, sub_self]
        have htame_w_ne : algebraicK2LocalTameHom (𝓞 F₀) F₀ w.1 ξ ≠ 0 := fun h0 ↦ hrem_w_ne <| by
          rw [DFinsupp.sub_apply, algebraicK2STameBoundary_apply, h0,
            DirectSum.of_eq_of_ne (β := A) ⟨v, hv⟩ w (Additive.ofMul u)
              (fun h ↦ hwv (congrArg Subtype.val h)),
            sub_zero]
        have hwM : M < w.1.asIdeal.absNorm := by
          by_contra hle
          exact w.2 (Finset.mem_coe.mpr (Iwasawa.mem_primeNormFinset_iff.mpr (not_lt.mp hle)))
        have hwB : Iwasawa.bassTatePrimeBound F₀ < w.1.asIdeal.absNorm := lt_of_le_of_lt hM hwM
        have hβ_not_w : β ∉ w.1.asIdeal := fun hmem ↦
          not_le_of_gt hwB (hcofβ w.1 hwv hmem)
        have hxy_mem_w : x ∈ w.1.asIdeal ∨ y ∈ w.1.asIdeal := by
          by_contra hnot_or
          have hnot_xy := not_or.mp hnot_or
          have hval_xy : w.1.valuation F₀ ((ux * uy⁻¹ : F₀ˣ) : F₀) = 1 := by
            rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
            have hvx : w.1.valuation F₀ (ux : F₀) = 1 := by
              change w.1.valuation F₀ (algebraMap (𝓞 F₀) F₀ x) = 1
              rw [w.1.valuation_of_algebraMap, w.1.intValuation_eq_one_iff]
              exact hnot_xy.1
            have hvy : w.1.valuation F₀ (uy : F₀) = 1 := by
              change w.1.valuation F₀ (algebraMap (𝓞 F₀) F₀ y) = 1
              rw [w.1.valuation_of_algebraMap, w.1.intValuation_eq_one_iff]
              exact hnot_xy.2
            rw [hvx, hvy, inv_one, mul_one]
          have hval_β : w.1.valuation F₀ (uβ : F₀) = 1 := by
            change w.1.valuation F₀ (algebraMap (𝓞 F₀) F₀ β) = 1
            rw [w.1.valuation_of_algebraMap, w.1.intValuation_eq_one_iff]
            exact hβ_not_w
          have htame0 : algebraicK2LocalTameHom (𝓞 F₀) F₀ w.1 ξ = 0 := by
            rw [algebraicK2LocalTameHom_eq_symm_heightOneTameHom,
              algebraicK2FieldAddEquivMilnor_milnorSym,
              DedekindBoundary.heightOneTameHom_eq_zero_of_valuation_eq_one (𝓞 F₀) F₀ w.1
                hval_xy hval_β,
              map_zero]
          exact htame_w_ne htame0
        have hw_lt : w.1.asIdeal.absNorm < n := by
          rw [← hvn]
          rcases hxy_mem_w with hxw | hyw
          · have hpos : 0 < (Algebra.norm ℤ x).natAbs :=
              Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hx0)
            exact lt_of_le_of_lt
              (Nat.le_of_dvd hpos (Iwasawa.absNorm_dvd_natAbs_norm_of_mem hxw)) hNx
          · have hpos : 0 < (Algebra.norm ℤ y).natAbs :=
              Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hy0)
            exact lt_of_le_of_lt
              (Nat.le_of_dvd hpos (Iwasawa.absNorm_dvd_natAbs_norm_of_mem hyw)) hNy
        exact ih w.1.asIdeal.absNorm hw_lt w.1 w.2 rfl (Additive.toMul (rem w))
      have hsum : dS ξ - rem = DirectSum.of A ⟨v, hv⟩ (Additive.ofMul u) := sub_sub_cancel _ _
      rw [← hsum]
      exact dS.range.sub_mem ⟨ξ, rfl⟩ hrem_range
  intro y
  have hy_eq : y = ∑ w ∈ y.support, DirectSum.of A w (y w) :=
    (DFinsupp.sum_single (f := y)).symm
  rw [hy_eq]
  exact AddSubgroup.sum_mem dS.range fun w _ ↦
    hsingle w.1.asIdeal.absNorm w.1 w.2 rfl (Additive.toMul (y w))


/-- **Level-`n` Projection Identity for `algebraicK2PadicSymbol`**: projecting the `ℓ`-adic
algebraic $K_2$ Galois symbol to finite level `n` recovers `algebraicK2GaloisSymbolUnmod F₀ (ℓ ^ n)`
(`\label{thm:sc-ltp-symbol-compat}`). -/
theorem limit_proj_symbol
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (F₀ : Type) [Field F₀] [NumberField F₀] (n : ℕ)
    (hm : IsUnit ((ℓ ^ n : ℕ) : F₀)) (z : Additive (AlgebraicK2 F₀)) :
    Iwasawa.InverseLimitSymbol.cohomInverseLimitProj F₀ ℓ n
        (Iwasawa.ProjectiveLimitComparison.absPadicLineH2ToCohomLim ℓ F₀
          (Iwasawa.NumberFieldChern.algebraicK2PadicSymbol ℓ F₀ z)) =
      algebraicK2GaloisSymbolUnmod F₀ (ℓ ^ n) hm z := by
  let _ := Iwasawa.ProjectiveGaloisSymbol.instAddCommGroupKummerTensorSquare F₀ (ℓ ^ n)
  let lhs : Additive (AlgebraicK2 F₀) →+
      H2 (AbsoluteGaloisGroup F₀)
        (Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare F₀ (ℓ ^ n)) :=
    (Iwasawa.InverseLimitSymbol.cohomInverseLimitProj F₀ ℓ n).comp
      ((Iwasawa.ProjectiveLimitComparison.absPadicLineH2ToCohomLim ℓ F₀).toAddMonoidHom.comp
        (Iwasawa.NumberFieldChern.algebraicK2PadicSymbol ℓ F₀))
  suffices hEq : lhs = algebraicK2GaloisSymbolUnmod F₀ (ℓ ^ n) hm from DFunLike.congr_fun hEq z
  refine additiveAlgebraicK2_hom_ext fun a b ↦ ?_
  change Iwasawa.InverseLimitSymbol.cohomInverseLimitProj F₀ ℓ n
      (Iwasawa.ProjectiveLimitComparison.absPadicLineH2ToCohomLim ℓ F₀
        (Iwasawa.NumberFieldChern.algebraicK2PadicSymbol ℓ F₀
          (Additive.ofMul (Algebra.KTheory.milnorSym a b)))) =
    algebraicK2GaloisSymbolUnmod F₀ (ℓ ^ n) hm (Additive.ofMul (Algebra.KTheory.milnorSym a b))
  rw [Iwasawa.NumberFieldChern.algebraicK2PadicSymbol_milnorSym,
    ← Iwasawa.MilnorTateSymbol.tatePadicGaloisSymbol_symbol₂,
    Iwasawa.MilnorTateSymbol.absPadicLineH2ToCohomLim_tatePadicGaloisSymbol,
    Iwasawa.InverseLimitSymbol.cohomInverseLimitProj_pAdicTateSymbol F₀ ℓ
      (IsUnit.mk0 (ℓ : F₀) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) n,
    Iwasawa.ProjectiveGaloisSymbol.galoisSymbolUnmod_symbol₂,
    algebraicK2GaloisSymbolUnmod_milnorSym]

/-- **$S$-Unit Symbol Range Factorization for `algebraicK2PadicSymbol`**: when the Dedekind tame
kernel on `S_star` equals `sUnitSymbolSubgroup F₀ S_star`, the `ℓ`-adic Galois symbol of every
element of `algebraicK2STameKernel (𝓞 F₀) F₀ S_star` lies in the image of `sSupToAbsPadicLineH2`
(`\label{thm:sc-ltp-symbol-compat}`). -/
theorem padic_symbol_range
    (ℓ : ℕ) [Fact ℓ.Prime] (F₀ : Type) [Field F₀] [NumberField F₀]
    (S_star : Finset (HeightOneSpectrum (𝓞 F₀)))
    (hS_div : primeDivisorsSet F₀ ℓ ⊆ (S_star : Set (HeightOneSpectrum (𝓞 F₀))))
    (hstab : DedekindBoundary.tameKernel (𝓞 F₀) F₀
        (S_star : Set (HeightOneSpectrum (𝓞 F₀))) =
      NormFiltration.sUnitSymbolSubgroup F₀ S_star)
    (z : algebraicK2STameKernel (𝓞 F₀) F₀ (S_star : Set (HeightOneSpectrum (𝓞 F₀)))) :
    ∃ y, sSupToAbsPadicLineH2 ℓ hS_div 2 y =
      Iwasawa.NumberFieldChern.algebraicK2PadicSymbol ℓ F₀ z.1 := by
  let S : Set (HeightOneSpectrum (𝓞 F₀)) := (S_star : Set (HeightOneSpectrum (𝓞 F₀)))
  let φ : TauCeti.MilnorKGroup F₀ 2 →+
      H2 (Field.absoluteGaloisGroup F₀)
        (Iwasawa.CyclotomicTwist.PadicTateLine (continuousLocalCyclotomicCharacter ℓ F₀) 2) :=
    (Iwasawa.NumberFieldChern.algebraicK2PadicSymbol ℓ F₀).comp
      (algebraicK2FieldAddEquivMilnor F₀).symm.toAddMonoidHom
  let H_rng : AddSubgroup (TauCeti.MilnorKGroup F₀ 2) :=
    (sSupToAbsPadicLineH2 ℓ hS_div 2).range.comap φ
  have hle : NormFiltration.sUnitSymbolSubgroup F₀ S_star ≤ H_rng := by
    rw [NormFiltration.sUnitSymbolSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨u, w, rfl⟩
    have hu : Iwasawa.ProjectiveLimitComparison.valSupportSet F₀ u.1 ⊆ S := fun v hv ↦ by
      by_contra hvS
      have huS : u.1 ∈ S.unit F₀ := u.2
      rw [Set.mem_unit_iff] at huS
      exact (Iwasawa.ProjectiveLimitComparison.mem_valSupportSet_iff.mp hv) (huS v hvS)
    have hw : Iwasawa.ProjectiveLimitComparison.valSupportSet F₀ w.1 ⊆ S := fun v hv ↦ by
      by_contra hvS
      have hwS : w.1 ∈ S.unit F₀ := w.2
      rw [Set.mem_unit_iff] at hwS
      exact (Iwasawa.ProjectiveLimitComparison.mem_valSupportSet_iff.mp hv) (hwS v hvS)
    refine ⟨Iwasawa.MilnorTateSymbol.sSupTUnitPadicCup ℓ F₀ S hS_div S_star.finite_toSet hu hw, ?_⟩
    dsimp only [φ]
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      algebraicK2FieldAddEquivMilnor_symm_milnorSymbolTwo,
      Iwasawa.NumberFieldChern.algebraicK2PadicSymbol_milnorSym,
      Iwasawa.MilnorTateSymbol.kummerPadicCup_eq_sSupToAbs ℓ F₀ S_star.finite_toSet hS_div hu hw]
  have hz_mil : algebraicK2FieldAddEquivMilnor F₀ z.1 ∈
      NormFiltration.sUnitSymbolSubgroup F₀ S_star := by
    rw [← hstab]
    exact (algebraicK2STameKernelEquivMilnor (𝓞 F₀) F₀ S z).2
  obtain ⟨y, hy⟩ := hle hz_mil
  refine ⟨y, hy.trans ?_⟩
  dsimp only [φ]
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]


end PaperLib.NumberTheory.Iwasawa.SouleChern.LocalTamePower
