/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.DeRhamFiltration

import Mathlib.Data.ZMod.Basic
import TauCeti.RingTheory.AdicCompletion.Regular

/-!
# Discrete Valuation Structure, Period-Field Localization, and Sharpness for `BDeRham`

Under standard Lean axioms, building on
`PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.DeRhamFiltration`,
this module proves Fontaine's necessary and sufficient discrete valuation ring criterion for
principal ideal completions, specializes the discrete valuation ring, residue-field, localization,
fraction-field, and Hodge–Tate graded structures to `BDeRhamPlus R p` and `BDeRham R p` over
general `(p)`-adically complete commutative rings `R`, and establishes classical power-series and
unramified `p`-adic witnesses alongside sharpness counterexamples:

1. **Fontaine's necessary-and-sufficient principal-adic DVR criterion**:
   `pow_notMem_pow_succ_of_regular`, `isDiscreteValuationRing_adicCompletion_span_iff`,
   `isLocalizationAway_of_dvr`, and `isFractionRing_localizationAway_of_dvr`.
2. **General ring-level valuation, localization, and graded twists on `BDeRhamPlus` and
   `BDeRham`**: `isMaximal_ker_fontaineThetaInvertP_iff_isField`, `isDomain_bDeRhamPlus`,
   `isLocalRing_bDeRhamPlus`, `isDiscreteValuationRing_bDeRhamPlus`, `irreducible_of_bDeRhamPlus`,
   `bDeRhamPlusResidueEquiv`, `isFractionRing_bDeRham`, `isLocalizationAway_bDeRham`,
   `bDeRhamEquivLocalizationAway`, `bDeRhamEquivFractionRing`, `isField_bDeRham`, `grBDeRham`,
   `grBDeRhamEquivInvertP`, and `grBDeRhamTensorEquiv`.
3. **Classical witnesses and sharpness counterexamples**: formal power series DVR witness on
   `ℚ[X]` at `(X)` (`isDiscreteValuationRing_adicCompletion_ratPolyX`,
   `adicCompletionRatPolyXResidueEquiv`), unramified `p`-adic witness
   `bDeRhamPlusPadicIntEquiv : BDeRhamPlus ℤ_[p] p ≃+* ℚ_[p]` with
   `not_isDiscreteValuationRing_bDeRhamPlus_padicInt`, prime-principal domain theorem
   `isDomain_adicCompletion_span_of_isPrime`, and sharpness counterexamples on `ℤ[X]` at `(X)`,
   `ℚ` at `(0)`, and `ZMod 8` at `(2)`.
-/

public section

universe u v

open Ideal Polynomial TauCeti.Perfectoid
open scoped nonZeroDivisors TensorProduct

namespace PaperLib.FontaineTheory.DeRhamValuation

/-! ### 1. Fontaine's necessary-and-sufficient principal-adic DVR criterion -/

section PrincipalAdicDVRCriterion

variable {A : Type u} [CommRing A]

/-- A non-zero-divisor generating a proper ideal satisfies `ξ ^ n ∉ (span {ξ}) ^ (n + 1)` for all
`n : ℕ`. -/
theorem pow_notMem_pow_succ_of_regular {ξ : A} (hreg : ξ ∈ A⁰) (hne_top : span {ξ} ≠ ⊤)
    (n : ℕ) : ξ ^ n ∉ (span {ξ}) ^ (n + 1) := by
  intro hmem
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨b, hb⟩ := hmem
  have hpow_reg : ξ ^ n ∈ A⁰ := Submonoid.pow_mem A⁰ hreg n
  have hzero : ξ ^ n * (1 - ξ * b) = 0 := by
    calc ξ ^ n * (1 - ξ * b)
        = ξ ^ n - ξ ^ (n + 1) * b := by
          rw [pow_succ]
          ring
      _ = 0 := sub_eq_zero.mpr hb
  have hunit_eq : 1 - ξ * b = 0 :=
    (mem_nonZeroDivisors_iff.mp hpow_reg).1 (1 - ξ * b) hzero
  have hunit : IsUnit ξ := IsUnit.of_mul_eq_one b (sub_eq_zero.mp hunit_eq).symm
  exact hne_top (Ideal.span_singleton_eq_top.mpr hunit)

/-- **Fontaine's Necessary and Sufficient Principal-Adic DVR Criterion**:
`AdicCompletion (span {ξ}) A` is an integral domain and a discrete valuation ring with irreducible
uniformizer `of _ A ξ` if and only if `span {ξ}` is maximal in `A` and
`ξ ^ n ∉ (span {ξ}) ^ (n + 1)` for every `n : ℕ`. -/
theorem isDiscreteValuationRing_adicCompletion_span_iff (ξ : A) :
    ((span {ξ}).IsMaximal ∧ ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1)) ↔
      ∃ (_ : IsDomain (AdicCompletion (span {ξ}) A)),
        IsDiscreteValuationRing (AdicCompletion (span {ξ}) A) ∧
          Irreducible (AdicCompletion.of (span {ξ}) A ξ) := by
  classical
  let ϖ : AdicCompletion (span {ξ}) A := AdicCompletion.of (span {ξ}) A ξ
  have hϖ_alg : algebraMap A (AdicCompletion (span {ξ}) A) ξ = ϖ := rfl
  refine ⟨fun ⟨hmax, hnondeg⟩ ↦ ?_, fun ⟨hdom, hdvr, hirr⟩ ↦ ?_⟩
  · let _ : IsLocalRing (AdicCompletion (span {ξ}) A) :=
      AdicCompletion.isLocalRing_of_isMaximal hmax
    have hmaxB : IsLocalRing.maximalIdeal (AdicCompletion (span {ξ}) A) = span {ϖ} := by
      rw [AdicCompletion.maximalIdeal_of_isMaximal hmax, hϖ_alg]
    have hpow_ne : ∀ n : ℕ, ϖ ^ n ≠ 0 := by
      intro n h0
      have hmem : AdicCompletion.of (span {ξ}) A (ξ ^ n) ∈ adicFiltration (span {ξ}) (n + 1) := by
        have hpow_alg : AdicCompletion.of (span {ξ}) A (ξ ^ n) = ϖ ^ n :=
          map_pow (algebraMap A (AdicCompletion (span {ξ}) A)) ξ n
        rw [hpow_alg, h0]
        exact zero_mem _
      exact hnondeg n ((of_mem_adicFiltration_iff (I := span {ξ}) (k := n + 1)).mp hmem)
    have hfactor : ∀ {x : AdicCompletion (span {ξ}) A}, x ≠ 0 →
        ∃ k : ℕ, ∃ u : (AdicCompletion (span {ξ}) A)ˣ, x = (u : _) * ϖ ^ k := by
      intro x hx
      have hex : ∃ m : ℕ, x ∉ adicFiltration (span {ξ}) m := by
        by_contra! hall
        exact hx (Ideal.mem_bot.mp (iInf_adicFiltration_eq_bot (span {ξ}) ▸
          Ideal.mem_iInf.mpr hall))
      let m := Nat.find hex
      have hm_spec : x ∉ adicFiltration (span {ξ}) m := Nat.find_spec hex
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hpos
        · exact False.elim (hm_spec (hm0 ▸ adicFiltration_zero (span {ξ}) ▸ Submodule.mem_top))
        · exact hpos
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hk_mem : x ∈ adicFiltration (span {ξ}) k := by
        by_contra hkn
        exact Nat.find_min hex (show k < m by omega) hkn
      have hk1_not : x ∉ adicFiltration (span {ξ}) (k + 1) := by
        rwa [show k + 1 = m by omega]
      rw [adicFiltration_span_singleton] at hk_mem hk1_not
      obtain ⟨u₀, hu₀⟩ := Ideal.mem_span_singleton.mp hk_mem
      have hu₀_unit : IsUnit u₀ := by
        rw [← IsLocalRing.notMem_maximalIdeal, hmaxB, Ideal.mem_span_singleton]
        rintro ⟨v, rfl⟩
        refine hk1_not (Ideal.mem_span_singleton.mpr ⟨v, ?_⟩)
        rw [hu₀, pow_succ]
        ring
      refine ⟨k, hu₀_unit.unit, ?_⟩
      rw [IsUnit.unit_spec, mul_comm]
      exact hu₀
    have _ : Nontrivial (AdicCompletion (span {ξ}) A) := ⟨⟨1, 0, pow_zero ϖ ▸ hpow_ne 0⟩⟩
    have _ : NoZeroDivisors (AdicCompletion (span {ξ}) A) :=
      ⟨fun {x y} hxy ↦ by
        by_contra! hne
        obtain ⟨k, u, rfl⟩ := hfactor hne.1
        obtain ⟨ℓ, v, rfl⟩ := hfactor hne.2
        have hprod : ((u * v : (AdicCompletion (span {ξ}) A)ˣ) : _) * ϖ ^ (k + ℓ) = 0 := by
          calc ((u * v : (AdicCompletion (span {ξ}) A)ˣ) : _) * ϖ ^ (k + ℓ)
              = ((u : _) * ϖ ^ k) * ((v : _) * ϖ ^ ℓ) := by
                rw [Units.val_mul, pow_add]
                ring
            _ = 0 := hxy
        exact hpow_ne (k + ℓ) ((u * v).isUnit.mul_right_eq_zero.mp hprod)⟩
    let hdom : IsDomain (AdicCompletion (span {ξ}) A) := NoZeroDivisors.to_isDomain _
    have hirr : Irreducible ϖ :=
      IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal ϖ (pow_one ϖ ▸ hpow_ne 1) hmaxB
    refine ⟨hdom, ⟨IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨ϖ, hirr, fun {x} hx ↦ ?_⟩, hirr⟩⟩
    obtain ⟨k, u, rfl⟩ := hfactor hx
    exact ⟨k, u, mul_comm _ _⟩
  · have hmax_span : (span {ϖ}).IsMaximal := by
      rw [← hirr.maximalIdeal_eq]
      infer_instance
    have hfil1 : adicFiltration (span {ξ}) 1 = span {ϖ} := by
      rw [adicFiltration_span_singleton, pow_one]
    have hquot_equiv : (AdicCompletion (span {ξ}) A ⧸ span {ϖ}) ≃+* (A ⧸ span {ξ}) :=
      (Ideal.quotEquivOfEq hfil1.symm).trans
        ((adicQuotientEquiv (span {ξ}) 1).trans (Ideal.quotEquivOfEq (pow_one (span {ξ}))))
    have hfield_A : IsField (A ⧸ span {ξ}) :=
      isField_of_ringEquiv hquot_equiv
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient (span {ϖ})).mp hmax_span)
    refine ⟨(Ideal.Quotient.maximal_ideal_iff_isField_quotient (span {ξ})).mpr hfield_A,
      fun n hmem ↦ ?_⟩
    have hfil : ϖ ^ n ∈ adicFiltration (span {ξ}) (n + 1) := by
      have hpow_alg : ϖ ^ n = AdicCompletion.of (span {ξ}) A (ξ ^ n) :=
        (map_pow (algebraMap A (AdicCompletion (span {ξ}) A)) ξ n).symm
      rw [hpow_alg, of_mem_adicFiltration_iff]
      exact hmem
    rw [adicFiltration_span_singleton, Ideal.mem_span_singleton] at hfil
    obtain ⟨c, hc⟩ := hfil
    have hpow_ne : ϖ ^ n ≠ 0 := pow_ne_zero n hirr.ne_zero
    have hc_unit : ϖ * c = 1 :=
      mul_left_cancel₀ hpow_ne (by
        calc ϖ ^ n * (ϖ * c)
            = ϖ ^ (n + 1) * c := by
              rw [pow_succ]
              ring
          _ = ϖ ^ n * 1 := by rw [← hc, mul_one])
    exact hirr.not_isUnit (IsUnit.of_mul_eq_one c hc_unit)

end PrincipalAdicDVRCriterion

section GeneralDVRFraction

/-- Over any discrete valuation ring `D` with irreducible uniformizer `ϖ`, every fraction ring `L`
of `D` is canonically a localization of `D` away from `ϖ`. -/
theorem isLocalizationAway_of_dvr {D : Type u} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] {ϖ : D} (hϖ : Irreducible ϖ) (L : Type v) [CommRing L]
    [Algebra D L] [IsFractionRing D L] : IsLocalization.Away ϖ L := by
  refine IsLocalization.Away.mk ϖ
    (IsLocalization.map_units L (⟨ϖ, mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero⟩ : D⁰))
    (fun s ↦ ?_)
    (fun a b hab ↦ ⟨0, by simp [IsFractionRing.injective D L hab]⟩)
  obtain ⟨⟨a, b⟩, hs⟩ := IsLocalization.surj D⁰ s
  have hb0 : (b : D) ≠ 0 := nonZeroDivisors.ne_zero b.2
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
  refine ⟨n, a * ↑u⁻¹, ?_⟩
  have hsu : s * (algebraMap D L ↑u * algebraMap D L ϖ ^ n) = algebraMap D L a := by
    simpa [hu, map_mul, map_pow] using hs
  calc s * algebraMap D L ϖ ^ n
      = s * (algebraMap D L ↑u * algebraMap D L ϖ ^ n) * algebraMap D L ↑u⁻¹ := by
        have h1 : algebraMap D L (u : D) * algebraMap D L ↑u⁻¹ = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        calc s * algebraMap D L ϖ ^ n
            = s * algebraMap D L ϖ ^ n * (algebraMap D L ↑u * algebraMap D L ↑u⁻¹) := by
              rw [h1, mul_one]
          _ = s * (algebraMap D L ↑u * algebraMap D L ϖ ^ n) * algebraMap D L ↑u⁻¹ := by ring
    _ = algebraMap D L (a * ↑u⁻¹) := by rw [hsu, map_mul]

/-- Over any discrete valuation ring `D` with irreducible uniformizer `ϖ`, `Localization.Away ϖ`
is a fraction ring of `D`. -/
theorem isFractionRing_localizationAway_of_dvr {D : Type u} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] {ϖ : D} (hϖ : Irreducible ϖ) :
    IsFractionRing D (Localization.Away ϖ) := by
  have hle : Submonoid.powers ϖ ≤ D⁰ :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
  refine IsLocalization.of_le_of_exists_dvd (Submonoid.powers ϖ) D⁰ hle fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.ne_zero hx)
    hϖ
  exact ⟨ϖ ^ n, ⟨n, rfl⟩, hn.dvd⟩

end GeneralDVRFraction

/-! ### 2. General ring-level valuation, localization, and graded twists on `BDeRhamPlus` and
`BDeRham` -/

section AdicSpanHelpers

private lemma isDomain_of_eq_span {A : Type u} [CommRing A] {I : Ideal A} {ξ : A}
    (hI : I = span {ξ}) (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1)) : IsDomain (AdicCompletion I A) := by
  subst hI
  exact ((isDiscreteValuationRing_adicCompletion_span_iff ξ).mp ⟨hmax, hnondeg⟩).1

private lemma isLocalRing_of_eq_span {A : Type u} [CommRing A] {I : Ideal A} {ξ : A}
    (hI : I = span {ξ}) (hmax : (span {ξ}).IsMaximal) : IsLocalRing (AdicCompletion I A) := by
  subst hI
  exact AdicCompletion.isLocalRing_of_isMaximal hmax

private lemma isDVR_of_eq_span {A : Type u} [CommRing A] {I : Ideal A} {ξ : A}
    (hI : I = span {ξ}) (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1)) [IsDomain (AdicCompletion I A)] :
    IsDiscreteValuationRing (AdicCompletion I A) := by
  subst hI
  exact ((isDiscreteValuationRing_adicCompletion_span_iff ξ).mp ⟨hmax, hnondeg⟩).2.1

private lemma irreducible_of_eq_span {A : Type u} [CommRing A] {I : Ideal A} {ξ : A}
    (hI : I = span {ξ}) (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1)) :
    Irreducible (AdicCompletion.of I A ξ) := by
  subst hI
  exact ((isDiscreteValuationRing_adicCompletion_span_iff ξ).mp ⟨hmax, hnondeg⟩).2.2

end AdicSpanHelpers

section BDeRhamGeneralDVR

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- When `fontaineThetaInvertP R p` is surjective, `ker(fontaineThetaInvertP R p)` is maximal if
and only if `Localization.Away (p : R)` is a field. -/
theorem isMaximal_ker_fontaineThetaInvertP_iff_isField
    (hsurj : Function.Surjective (fontaineThetaInvertP R p)) :
    (RingHom.ker (fontaineThetaInvertP R p)).IsMaximal ↔ IsField (Localization.Away (p : R)) := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  let e := RingHom.quotientKerEquivOfSurjective hsurj
  exact ⟨isField_of_ringEquiv e, isField_of_ringEquiv e.symm⟩

/-- General ring-level integral domain structure on `BDeRhamPlus R p` when
`ker(fontaineThetaInvertP R p) = span {ξ}` is maximal and `∀ n, ξ ^ n ∉ (span {ξ}) ^ (n + 1)`. -/
theorem isDomain_bDeRhamPlus
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1)) :
    IsDomain (BDeRhamPlus R p) :=
  isDomain_of_eq_span hker hmax hnondeg

/-- General ring-level local ring structure on `BDeRhamPlus R p` when `ker(θ[1/p]) = span {ξ}` is
maximal. -/
theorem isLocalRing_bDeRhamPlus
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal) :
    IsLocalRing (BDeRhamPlus R p) :=
  isLocalRing_of_eq_span hker hmax

/-- General ring-level DVR structure on `BDeRhamPlus R p` when `ker(θ[1/p]) = span {ξ}` is maximal
and `∀ n, ξ ^ n ∉ (span {ξ}) ^ (n + 1)`. -/
theorem isDiscreteValuationRing_bDeRhamPlus
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1)) :
    let _ : IsDomain (BDeRhamPlus R p) := isDomain_bDeRhamPlus hker hmax hnondeg
    IsDiscreteValuationRing (BDeRhamPlus R p) := by
  let _ : IsDomain (AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
      (Localization.Away (p : WittVector p (PreTilt R p)))) :=
    isDomain_of_eq_span hker hmax hnondeg
  exact isDVR_of_eq_span hker hmax hnondeg

/-- Irreducibility of the uniformizer `algebraMap _ (BDeRhamPlus R p) ξ` in `BDeRhamPlus R p`. -/
theorem irreducible_of_bDeRhamPlus
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1)) :
    Irreducible
      (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p) ξ) :=
  irreducible_of_eq_span hker hmax hnondeg

/-- Canonical ring isomorphism `ResidueField (BDeRhamPlus R p) ≃+* Localization.Away (p : R)`
induced by `fontaineThetaDeRham R p` whenever `fontaineThetaInvertP R p` is surjective and its
kernel is maximal and principal. -/
@[expose] noncomputable def bDeRhamPlusResidueEquiv
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal)
    (hsurj : Function.Surjective (fontaineThetaInvertP R p)) :
    let _ : IsLocalRing (BDeRhamPlus R p) := isLocalRing_bDeRhamPlus hker hmax
    IsLocalRing.ResidueField (BDeRhamPlus R p) ≃+* Localization.Away (p : R) := by
  let _ : IsLocalRing (BDeRhamPlus R p) := isLocalRing_bDeRhamPlus hker hmax
  have hsurj_dR : Function.Surjective (fontaineThetaDeRham R p) :=
    (surjective_fontaineThetaDeRham_iff R p).mpr hsurj
  have hfield : IsField (Localization.Away (p : R)) :=
    (isMaximal_ker_fontaineThetaInvertP_iff_isField hsurj).mp (hker ▸ hmax)
  let _ : Field (Localization.Away (p : R)) := hfield.toField
  have hmax_ker : RingHom.ker (fontaineThetaDeRham R p) =
      IsLocalRing.maximalIdeal (BDeRhamPlus R p) :=
    IsLocalRing.ker_eq_maximalIdeal (fontaineThetaDeRham R p) hsurj_dR
  exact (Ideal.quotEquivOfEq hmax_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj_dR)

/-- `bDeRhamPlusResidueEquiv` evaluates residue classes via `fontaineThetaDeRham R p`. -/
theorem bDeRhamPlusResidueEquiv_residue
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal)
    (hsurj : Function.Surjective (fontaineThetaInvertP R p))
    (x : BDeRhamPlus R p) :
    let _ : IsLocalRing (BDeRhamPlus R p) := isLocalRing_bDeRhamPlus hker hmax
    bDeRhamPlusResidueEquiv hker hmax hsurj (IsLocalRing.residue (BDeRhamPlus R p) x) =
      fontaineThetaDeRham R p x :=
  rfl

/-- Under Fontaine's DVR hypotheses on `ker(θ[1/p]) = span {ξ}`, `BDeRham R p` is the fraction ring
of `BDeRhamPlus R p`. -/
theorem isFractionRing_bDeRham
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1)) :
    let _ : IsDomain (BDeRhamPlus R p) := isDomain_bDeRhamPlus hker hmax hnondeg
    IsFractionRing (BDeRhamPlus R p) (BDeRham R p) := by
  let _ : IsDomain (BDeRhamPlus R p) := isDomain_bDeRhamPlus hker hmax hnondeg
  let _ : IsDiscreteValuationRing (BDeRhamPlus R p) :=
    isDiscreteValuationRing_bDeRhamPlus hker hmax hnondeg
  let ϖ : BDeRhamPlus R p :=
    algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p) ξ
  have hϖ : Irreducible ϖ := irreducible_of_bDeRhamPlus hker hmax hnondeg
  have hpow : Submonoid.powers ϖ ≤ bDeRhamGenSubmonoid R p :=
    Submonoid.powers_le.mpr (Submonoid.subset_closure ⟨ξ, hker, rfl⟩)
  have hle : bDeRhamGenSubmonoid R p ≤ (BDeRhamPlus R p)⁰ := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    apply mem_nonZeroDivisors_of_ne_zero
    intro ha0
    have hξ_mem : ξ ∈ span {a} := ha ▸ hker ▸ Ideal.mem_span_singleton_self ξ
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hξ_mem
    have ha0' : algebraMap _ (BDeRhamPlus R p) a = 0 := ha0
    have hϖ_eq : ϖ =
        algebraMap _ (BDeRhamPlus R p) a * algebraMap _ (BDeRhamPlus R p) c := by
      rw [← map_mul, ← hc]
    exact hϖ.ne_zero (by rw [hϖ_eq, ha0', zero_mul])
  refine IsLocalization.of_le_of_exists_dvd (bDeRhamGenSubmonoid R p)
    (BDeRhamPlus R p)⁰ hle fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (nonZeroDivisors.ne_zero hx) hϖ
  exact ⟨ϖ ^ n, hpow ⟨n, rfl⟩, hn.dvd⟩

/-- Under Fontaine's DVR hypotheses, `BDeRham R p` satisfies
`IsLocalization.Away (algebraMap _ (BDeRhamPlus R p) ξ)`. -/
theorem isLocalizationAway_bDeRham
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1)) :
    IsLocalization.Away
      (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p) ξ)
      (BDeRham R p) := by
  let _ : IsDomain (BDeRhamPlus R p) := isDomain_bDeRhamPlus hker hmax hnondeg
  let _ : IsDiscreteValuationRing (BDeRhamPlus R p) :=
    isDiscreteValuationRing_bDeRhamPlus hker hmax hnondeg
  let _ : IsFractionRing (BDeRhamPlus R p) (BDeRham R p) :=
    isFractionRing_bDeRham hker hmax hnondeg
  exact isLocalizationAway_of_dvr (D := BDeRhamPlus R p)
    (irreducible_of_bDeRhamPlus hker hmax hnondeg) (BDeRham R p)

/-- Canonical `BDeRhamPlus R p`-algebra isomorphism
`BDeRham R p ≃ₐ[BDeRhamPlus R p] Localization.Away (algebraMap _ (BDeRhamPlus R p) ξ)`. -/
@[expose] noncomputable def bDeRhamEquivLocalizationAway
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1)) :
    BDeRham R p ≃ₐ[BDeRhamPlus R p]
      Localization.Away
        (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p) ξ) := by
  let _ := isLocalizationAway_bDeRham hker hmax hnondeg
  exact IsLocalization.algEquiv
    (Submonoid.powers
      (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p) ξ))
    (BDeRham R p) _

/-- `bDeRhamEquivLocalizationAway` commutes with `algebraMap` from `BDeRhamPlus R p`. -/
theorem bDeRhamEquivLocalizationAway_algebraMap
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1))
    (x : BDeRhamPlus R p) :
    bDeRhamEquivLocalizationAway hker hmax hnondeg (algebraMap (BDeRhamPlus R p) (BDeRham R p) x) =
      algebraMap (BDeRhamPlus R p) _ x :=
  AlgEquiv.commutes _ x

/-- Canonical `BDeRhamPlus R p`-algebra isomorphism
`BDeRham R p ≃ₐ[BDeRhamPlus R p] FractionRing (BDeRhamPlus R p)`. -/
@[expose] noncomputable def bDeRhamEquivFractionRing
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1)) :
    let _ : IsDomain (BDeRhamPlus R p) := isDomain_bDeRhamPlus hker hmax hnondeg
    BDeRham R p ≃ₐ[BDeRhamPlus R p] FractionRing (BDeRhamPlus R p) := by
  let _ : IsDomain (BDeRhamPlus R p) := isDomain_bDeRhamPlus hker hmax hnondeg
  let _ : IsFractionRing (BDeRhamPlus R p) (BDeRham R p) :=
    isFractionRing_bDeRham hker hmax hnondeg
  exact IsLocalization.algEquiv (BDeRhamPlus R p)⁰ (BDeRham R p) (FractionRing (BDeRhamPlus R p))

/-- Under Fontaine's DVR hypotheses, `BDeRham R p` is a field. -/
theorem isField_bDeRham
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1)) :
    IsField (BDeRham R p) := by
  let _ : IsDomain (BDeRhamPlus R p) := isDomain_bDeRhamPlus hker hmax hnondeg
  let _ : IsFractionRing (BDeRhamPlus R p) (BDeRham R p) :=
    isFractionRing_bDeRham hker hmax hnondeg
  exact (IsFractionRing.toField (BDeRhamPlus R p)).toIsField

/-- The `i`-th graded piece `gr^i BDeRham R p` (`i : ℤ`) of Fontaine's period field `BDeRham R p`
under principal maximal non-nilpotent `ker(θ[1/p]) = span {ξ}`. -/
noncomputable abbrev grBDeRham
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1)) (i : ℤ) : Type u :=
  let _ : IsDomain (BDeRhamPlus R p) := isDomain_bDeRhamPlus hker hmax hnondeg
  let _ : IsDiscreteValuationRing (BDeRhamPlus R p) :=
    isDiscreteValuationRing_bDeRhamPlus hker hmax hnondeg
  let _ : Field (BDeRham R p) := (isField_bDeRham hker hmax hnondeg).toField
  dvrGraded (BDeRhamPlus R p) (BDeRham R p) i

/-- Additive/semilinear isomorphism `gr^i BDeRham R p ≃+ Localization.Away (p : R)` (intertwining
scalar multiplication via `bDeRhamPlusResidueEquiv`) when `fontaineThetaInvertP R p` is
surjective. -/
@[expose] noncomputable def grBDeRhamEquivInvertP
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1))
    (hsurj : Function.Surjective (fontaineThetaInvertP R p)) (i : ℤ) :
    grBDeRham hker hmax hnondeg i ≃+ Localization.Away (p : R) := by
  let _ : IsDomain (BDeRhamPlus R p) := isDomain_bDeRhamPlus hker hmax hnondeg
  let _ : IsDiscreteValuationRing (BDeRhamPlus R p) :=
    isDiscreteValuationRing_bDeRhamPlus hker hmax hnondeg
  let _ : Field (BDeRham R p) := (isField_bDeRham hker hmax hnondeg).toField
  let _ : IsFractionRing (BDeRhamPlus R p) (BDeRham R p) :=
    isFractionRing_bDeRham hker hmax hnondeg
  exact (dvrGradedEquivResidueField (D := BDeRhamPlus R p) (L := BDeRham R p)
    (irreducible_of_bDeRhamPlus hker hmax hnondeg) i).toAddEquiv.trans
    (bDeRhamPlusResidueEquiv hker hmax hsurj).toAddEquiv

/-- Tensor-product multiplicativity `gr^i BDeRham ⊗ gr^j BDeRham ≃ₗ gr^(i + j) BDeRham` over the
residue field of `BDeRhamPlus R p`. -/
@[expose] noncomputable def grBDeRhamTensorEquiv
    {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
    (hker : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
    (hmax : (span {ξ}).IsMaximal)
    (hnondeg : ∀ n : ℕ, ξ ^ n ∉ (span {ξ}) ^ (n + 1)) (i j : ℤ) :
    let _ : IsDomain (BDeRhamPlus R p) := isDomain_bDeRhamPlus hker hmax hnondeg
    let _ : IsDiscreteValuationRing (BDeRhamPlus R p) :=
      isDiscreteValuationRing_bDeRhamPlus hker hmax hnondeg
    let _ : Field (BDeRham R p) := (isField_bDeRham hker hmax hnondeg).toField
    let _ : IsFractionRing (BDeRhamPlus R p) (BDeRham R p) :=
      isFractionRing_bDeRham hker hmax hnondeg
    (grBDeRham hker hmax hnondeg i ⊗[IsLocalRing.ResidueField (BDeRhamPlus R p)]
      grBDeRham hker hmax hnondeg j)
      ≃ₗ[IsLocalRing.ResidueField (BDeRhamPlus R p)] grBDeRham hker hmax hnondeg (i + j) := by
  let _ : IsDomain (BDeRhamPlus R p) := isDomain_bDeRhamPlus hker hmax hnondeg
  let _ : IsDiscreteValuationRing (BDeRhamPlus R p) :=
    isDiscreteValuationRing_bDeRhamPlus hker hmax hnondeg
  let _ : Field (BDeRham R p) := (isField_bDeRham hker hmax hnondeg).toField
  let _ : IsFractionRing (BDeRhamPlus R p) (BDeRham R p) :=
    isFractionRing_bDeRham hker hmax hnondeg
  exact dvrGradedTensorEquiv (D := BDeRhamPlus R p) (L := BDeRham R p)
    (irreducible_of_bDeRhamPlus hker hmax hnondeg) i j

end BDeRhamGeneralDVR

/-! ### 3. Classical power-series and unramified `p`-adic witnesses, and sharpness counterexamples
-/

section ClassicalWitnessesAndSharpness

/-- In `ℚ[X]`, the principal ideal `span {X}` is maximal with quotient `≃+* ℚ`. -/
theorem isMaximal_span_X_rat : (span {(Polynomial.X : ℚ[X])}).IsMaximal := by
  have hker : RingHom.ker (Polynomial.evalRingHom (0 : ℚ)) = span {(Polynomial.X : ℚ[X])} := by
    ext f
    rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  have hsurj : Function.Surjective (Polynomial.evalRingHom (0 : ℚ)) :=
    fun q ↦ ⟨Polynomial.C q, Polynomial.eval_C⟩
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

/-- Non-vacuity witness: `AdicCompletion (span {X}) ℚ[X]` (`ℚ[[X]]`) is an integral domain. -/
scoped instance isDomain_adicCompletion_ratPolyX :
    IsDomain (AdicCompletion (span {(Polynomial.X : ℚ[X])}) ℚ[X]) :=
  AdicCompletion.isDomain_of_mem_nonZeroDivisors_of_isMaximal
    (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero) isMaximal_span_X_rat

/-- Non-vacuity witness: `AdicCompletion (span {X}) ℚ[X]` (`ℚ[[X]]`) is a discrete valuation ring
with irreducible uniformizer `of _ _ X`. -/
theorem isDiscreteValuationRing_adicCompletion_ratPolyX :
    IsDiscreteValuationRing (AdicCompletion (span {(Polynomial.X : ℚ[X])}) ℚ[X]) ∧
      Irreducible (AdicCompletion.of (span {(Polynomial.X : ℚ[X])}) ℚ[X] Polynomial.X) :=
  ⟨AdicCompletion.isDiscreteValuationRing_of_mem_nonZeroDivisors_of_isMaximal
    (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero) isMaximal_span_X_rat,
    AdicCompletion.irreducible_algebraMap_of_mem_nonZeroDivisors_of_isMaximal
      (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero) isMaximal_span_X_rat⟩

/-- Canonical residue-field isomorphism `ResidueField (AdicCompletion (span {X}) ℚ[X]) ≃+* ℚ`. -/
@[expose] noncomputable def adicCompletionRatPolyXResidueEquiv :
    let _ := AdicCompletion.isLocalRing_of_isMaximal isMaximal_span_X_rat
    IsLocalRing.ResidueField (AdicCompletion (span {(Polynomial.X : ℚ[X])}) ℚ[X]) ≃+* ℚ := by
  let _ := AdicCompletion.isLocalRing_of_isMaximal isMaximal_span_X_rat
  have hker : RingHom.ker (Polynomial.evalRingHom (0 : ℚ)) = span {(Polynomial.X : ℚ[X])} := by
    ext f
    rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  have hsurj : Function.Surjective (Polynomial.evalRingHom (0 : ℚ)) :=
    fun q ↦ ⟨Polynomial.C q, Polynomial.eval_C⟩
  exact (AdicCompletion.residueFieldEquivOfIsMaximal isMaximal_span_X_rat).trans
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj))

/-- `adicCompletionRatPolyXResidueEquiv` evaluates the residue class of `C q` to `q`. -/
theorem adicCompletionRatPolyXResidueEquiv_of_C (q : ℚ) :
    let _ := AdicCompletion.isLocalRing_of_isMaximal isMaximal_span_X_rat
    adicCompletionRatPolyXResidueEquiv
      (IsLocalRing.residue _
        (AdicCompletion.of (span {(Polynomial.X : ℚ[X])}) ℚ[X] (Polynomial.C q))) = q := by
  intro _
  unfold adicCompletionRatPolyXResidueEquiv
  simp only [RingEquiv.trans_apply, AdicCompletion.residueFieldEquivOfIsMaximal_residue,
    AdicCompletion.evalOneₐ_of]
  change Polynomial.evalRingHom (0 : ℚ) (Polynomial.C q) = q
  exact Polynomial.eval_C

section UnramifiedPadicWitness

variable (p : ℕ) [Fact p.Prime]

/-- `p` is not a unit in `ℤ_[p]`. -/
scoped instance instFactNotIsUnitPadicInt : Fact (¬IsUnit (p : ℤ_[p])) :=
  ⟨PadicInt.irreducible_p.not_isUnit⟩

/-- `ℤ_[p]` is `(p)`-adically complete. -/
scoped instance instIsAdicCompleteSpanPPadicInt : IsAdicComplete (span {(p : ℤ_[p])}) ℤ_[p] :=
  PadicInt.maximalIdeal_eq_span_p (p := p) ▸ inferInstance

/-- For `R = ℤ_[p]`, the perfection `PreTilt ℤ_[p] p` is canonically isomorphic to `ZMod p`. -/
@[expose] noncomputable def preTiltPadicIntEquiv : PreTilt ℤ_[p] p ≃+* ZMod p := by
  have hker : RingHom.ker (PadicInt.toZMod (p := p)) = span {(p : ℤ_[p])} := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
  let modPEquiv : ModP ℤ_[p] p ≃+* ZMod p :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective PadicInt.toZMod))
  let fwd : PreTilt ℤ_[p] p →+* ZMod p := modPEquiv.toRingHom.comp (PreTilt.coeff 0)
  let bwd : ZMod p →+* PreTilt ℤ_[p] p := ZMod.castHom dvd_rfl (PreTilt ℤ_[p] p)
  refine RingEquiv.ofRingHom fwd bwd (RingHom.ext_zmod _ _) ?_
  apply RingHom.ext
  intro x
  have hconst : ∀ n : ℕ, PreTilt.coeff n x = PreTilt.coeff 0 x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      apply modPEquiv.injective
      have hpow : modPEquiv (PreTilt.coeff (n + 1) x) ^ p =
          modPEquiv (PreTilt.coeff n x) := by
        rw [← map_pow, PreTilt.coeff_pow_p]
      rw [ZMod.pow_card] at hpow
      rw [hpow, ih]
  refine Perfection.ext fun n ↦ ?_
  have hbwd : ∀ z : ZMod p, PreTilt.coeff n (bwd z) = PreTilt.coeff 0 (bwd z) :=
    RingHom.congr_fun (RingHom.ext_zmod ((PreTilt.coeff n).comp bwd) ((PreTilt.coeff 0).comp bwd))
  change PreTilt.coeff n (bwd (fwd x)) = PreTilt.coeff n x
  rw [hconst n, hbwd (fwd x)]
  have h0 : PreTilt.coeff 0 (bwd (fwd x)) = modPEquiv.symm (fwd x) :=
    RingHom.congr_fun
      (RingHom.ext_zmod ((PreTilt.coeff 0).comp bwd) modPEquiv.symm.toRingHom) (fwd x)
  rw [h0]
  exact modPEquiv.symm_apply_apply (PreTilt.coeff 0 x)

/-- Every `n`-th perfection coordinate of `(preTiltPadicIntEquiv p).symm z` equals the canonical
`ZMod p` cast into `ModP ℤ_[p] p`. -/
@[simp]
theorem coeff_preTiltPadicIntEquiv_symm (n : ℕ) (z : ZMod p) :
    PreTilt.coeff n ((preTiltPadicIntEquiv p).symm z) =
      ZMod.castHom dvd_rfl (ModP ℤ_[p] p) z :=
  RingHom.congr_fun
    (RingHom.ext_zmod
      ((PreTilt.coeff n).comp (preTiltPadicIntEquiv p).symm.toRingHom)
      (ZMod.castHom dvd_rfl (ModP ℤ_[p] p)))
    z

/-- The unique ring endomorphism of `ℤ_[p]` is the identity. -/
theorem ringHom_padicInt_eq_id (φ : ℤ_[p] →+* ℤ_[p]) : φ = RingHom.id ℤ_[p] := by
  apply RingHom.ext
  intro x
  refine (PadicInt.ext_of_toZModPow (p := p)).mp fun n ↦ ?_
  have hmem : x - (x.appr n : ℤ_[p]) ∈ span {(p : ℤ_[p]) ^ n} := PadicInt.appr_spec n x
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  have hφ : φ x - φ (x.appr n) ∈ span {(p : ℤ_[p]) ^ n} := by
    refine Ideal.mem_span_singleton.mpr ⟨φ c, ?_⟩
    rw [← map_sub, hc, map_mul, map_pow, map_natCast]
  rw [map_natCast] at hφ
  have hsub : φ x - x = (φ x - (x.appr n : ℤ_[p])) - (x - (x.appr n : ℤ_[p])) := by ring
  have hker : φ x - x ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [PadicInt.ker_toZModPow, hsub]
    exact Ideal.sub_mem _ hφ hmem
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hker
  exact hker

/-- For unramified `ℤ_[p]`, Fontaine's map `WittVector.fontaineTheta ℤ_[p] p` is bijective. -/
theorem bijective_fontaineTheta_padicInt :
    Function.Bijective (WittVector.fontaineTheta ℤ_[p] p) := by
  let wittTiltEquiv : WittVector p (ZMod p) ≃+* WittVector p (PreTilt ℤ_[p] p) :=
    RingEquiv.ofBijective (WittVector.map (preTiltPadicIntEquiv p).symm.toRingHom)
      ⟨WittVector.map_injective _ (preTiltPadicIntEquiv p).symm.injective,
        WittVector.map_surjective _ (preTiltPadicIntEquiv p).symm.surjective⟩
  let e : ℤ_[p] ≃+* WittVector p (PreTilt ℤ_[p] p) :=
    (WittVector.equiv p).symm.trans wittTiltEquiv
  have hcomp : (WittVector.fontaineTheta ℤ_[p] p).comp e.toRingHom = RingHom.id ℤ_[p] :=
    ringHom_padicInt_eq_id p _
  have hright : Function.RightInverse e (WittVector.fontaineTheta ℤ_[p] p) :=
    fun z ↦ RingHom.congr_fun hcomp z
  have hleft : Function.LeftInverse e (WittVector.fontaineTheta ℤ_[p] p) := by
    intro w
    obtain ⟨z, rfl⟩ := e.surjective w
    exact congrArg e (hright z)
  exact ⟨hleft.injective, hright.surjective⟩

/-- Unramified `p`-adic witness: `BDeRhamPlus ℤ_[p] p` is canonically isomorphic as a ring to
`ℚ_[p]`, with `ker(fontaineThetaInvertP ℤ_[p] p) = ⊥`. -/
@[expose] noncomputable def bDeRhamPlusPadicIntEquiv : BDeRhamPlus ℤ_[p] p ≃+* ℚ_[p] := by
  have hker0 : RingHom.ker (WittVector.fontaineTheta ℤ_[p] p) = span {(0 : _)} := by
    rw [Ideal.span_singleton_zero, RingHom.ker_eq_bot_iff_eq_zero]
    intro w hw
    exact (bijective_fontaineTheta_padicInt p).1 (hw.trans (map_zero _).symm)
  have hker_inv : RingHom.ker (fontaineThetaInvertP ℤ_[p] p) = ⊥ := by
    rw [ker_fontaineThetaInvertP_eq_span hker0, map_zero, Ideal.span_singleton_zero]
  have _ : IsAdicComplete (RingHom.ker (fontaineThetaInvertP ℤ_[p] p))
      (Localization.Away (p : WittVector p (PreTilt ℤ_[p] p))) := by
    rw [hker_inv]
    infer_instance
  have hsurj : Function.Surjective (fontaineThetaInvertP ℤ_[p] p) :=
    surjective_fontaineThetaInvertP fun y ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hfrob : ∀ z : ModP ℤ_[p] p, z ^ p = z := by
        intro z
        have hkerZ : RingHom.ker (PadicInt.toZMod (p := p)) = span {(p : ℤ_[p])} := by
          rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
        let eZ : ModP ℤ_[p] p ≃+* ZMod p :=
          (Ideal.quotEquivOfEq hkerZ.symm).trans
            (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective PadicInt.toZMod))
        apply eZ.injective
        rw [map_pow, ZMod.pow_card]
      exact ⟨Ideal.Quotient.mk _ r, hfrob _⟩
  have hinj : Function.Injective (fontaineThetaInvertP ℤ_[p] p) :=
    (RingHom.injective_iff_ker_eq_bot _).mpr hker_inv
  let eTheta : Localization.Away (p : WittVector p (PreTilt ℤ_[p] p)) ≃+*
      Localization.Away (p : ℤ_[p]) :=
    RingEquiv.ofBijective (fontaineThetaInvertP ℤ_[p] p) ⟨hinj, hsurj⟩
  let _ : IsLocalization.Away (p : ℤ_[p]) ℚ_[p] :=
    isLocalizationAway_of_dvr PadicInt.irreducible_p ℚ_[p]
  let eLoc : Localization.Away (p : ℤ_[p]) ≃+* ℚ_[p] :=
    (IsLocalization.algEquiv (Submonoid.powers (p : ℤ_[p]))
      (Localization.Away (p : ℤ_[p])) ℚ_[p]).toRingEquiv
  exact (AdicCompletion.ofAlgEquiv
    (RingHom.ker (fontaineThetaInvertP ℤ_[p] p))).symm.toRingEquiv.trans (eTheta.trans eLoc)

/-- Because `BDeRhamPlus ℤ_[p] p ≃+* ℚ_[p]` is a field (`ker θ[1/p] = (0)`), it is not a discrete
valuation ring. -/
theorem not_isDiscreteValuationRing_bDeRhamPlus_padicInt :
    let _ : IsDomain (BDeRhamPlus ℤ_[p] p) :=
      (bDeRhamPlusPadicIntEquiv p).toMulEquiv.isDomain ℚ_[p]
    ¬IsDiscreteValuationRing (BDeRhamPlus ℤ_[p] p) := by
  intro hdom hdvr
  let _ : IsDomain (BDeRhamPlus ℤ_[p] p) := hdom
  let _ : IsDiscreteValuationRing (BDeRhamPlus ℤ_[p] p) := hdvr
  have hfield : IsField (BDeRhamPlus ℤ_[p] p) :=
    isField_of_ringEquiv (bDeRhamPlusPadicIntEquiv p).symm (Field.toIsField ℚ_[p])
  exact IsDiscreteValuationRing.not_isField (BDeRhamPlus ℤ_[p] p) hfield

end UnramifiedPadicWitness

/-- Whenever `ξ ∈ A⁰` and `span {ξ}` is prime, `AdicCompletion (span {ξ}) A` is an integral
domain. -/
theorem isDomain_adicCompletion_span_of_isPrime {A : Type u} [CommRing A] {ξ : A}
    (hreg : ξ ∈ A⁰) (hprime : (span {ξ}).IsPrime) :
    IsDomain (AdicCompletion (span {ξ}) A) := by
  classical
  let ϖ : AdicCompletion (span {ξ}) A := algebraMap A (AdicCompletion (span {ξ}) A) ξ
  have hϖ_reg : IsRegular ϖ := (isRegular_iff_mem_nonZeroDivisors.mpr hreg).adicCompletion
  let _ : IsDomain (A ⧸ span {ξ}) := Ideal.Quotient.isDomain (span {ξ})
  have _ : Nontrivial (AdicCompletion (span {ξ}) A) :=
    (AdicCompletion.evalOneₐ (span {ξ})).toRingHom.domain_nontrivial
  have hfactor : ∀ {x : AdicCompletion (span {ξ}) A}, x ≠ 0 →
      ∃ (k : ℕ) (u : AdicCompletion (span {ξ}) A),
        x = ϖ ^ k * u ∧ AdicCompletion.evalOneₐ (span {ξ}) u ≠ 0 := by
    intro x hx
    have hex : ∃ m : ℕ, x ∉ adicFiltration (span {ξ}) m := by
      by_contra! hall
      exact hx (Ideal.mem_bot.mp (iInf_adicFiltration_eq_bot (span {ξ}) ▸
        Ideal.mem_iInf.mpr hall))
    let m := Nat.find hex
    have hm_spec : x ∉ adicFiltration (span {ξ}) m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hpos
      · exact False.elim (hm_spec (hm0 ▸ adicFiltration_zero (span {ξ}) ▸ Submodule.mem_top))
      · exact hpos
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hk_mem : x ∈ adicFiltration (span {ξ}) k := by
      by_contra hkn
      exact Nat.find_min hex (show k < m by omega) hkn
    have hk1_not : x ∉ adicFiltration (span {ξ}) (k + 1) := by
      rwa [show k + 1 = m by omega]
    rw [adicFiltration_span_singleton] at hk_mem hk1_not
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hk_mem
    refine ⟨k, u, hu, fun hu0 ↦ hk1_not ?_⟩
    have hu_mem : u ∈ adicFiltration (span {ξ}) 1 := by
      rw [adicFiltration_one_eq_ker_evalOne]
      exact hu0
    rw [adicFiltration_span_singleton, pow_one, Ideal.mem_span_singleton] at hu_mem
    obtain ⟨v, rfl⟩ := hu_mem
    refine Ideal.mem_span_singleton.mpr ⟨v, ?_⟩
    rw [hu, pow_succ]
    ring
  have _ : NoZeroDivisors (AdicCompletion (span {ξ}) A) :=
    ⟨fun {x y} hxy ↦ by
        by_contra! hne
        obtain ⟨k, u, rfl, hu⟩ := hfactor hne.1
        obtain ⟨ℓ, v, rfl, hv⟩ := hfactor hne.2
        have huv_ne : u * v ≠ 0 := fun huv0 ↦
          mul_ne_zero hu hv (by rw [← map_mul, huv0, map_zero])
        have hprod : ϖ ^ (k + ℓ) * (u * v) = ϖ ^ (k + ℓ) * 0 := by
          rw [mul_zero]
          calc ϖ ^ (k + ℓ) * (u * v)
              = (ϖ ^ k * u) * (ϖ ^ ℓ * v) := by
                rw [pow_add]
                ring
            _ = 0 := hxy
        exact huv_ne ((hϖ_reg.pow (k + ℓ)).left hprod)⟩
  exact NoZeroDivisors.to_isDomain _

/-- Sharpness counterexample 1a: `AdicCompletion (span {X}) ℤ[X]` (`ℤ[[X]]`) is an integral
domain. -/
scoped instance isDomain_adicCompletion_intPolyX :
    IsDomain (AdicCompletion (span {(Polynomial.X : ℤ[X])}) ℤ[X]) := by
  have hker : RingHom.ker (Polynomial.evalRingHom (0 : ℤ)) = span {(Polynomial.X : ℤ[X])} := by
    ext f
    rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  have hprime : (span {(Polynomial.X : ℤ[X])}).IsPrime := by
    rw [← hker]
    exact RingHom.ker_isPrime _
  exact isDomain_adicCompletion_span_of_isPrime
    (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero) hprime

/-- Sharpness counterexample 1b: dropping maximality of `(ξ)` fails — `(X) ⊆ ℤ[X]` is not maximal,
and `AdicCompletion (span {X}) ℤ[X]` is not a discrete valuation ring. -/
theorem not_isDiscreteValuationRing_adicCompletion_intPolyX :
    ¬(span {(Polynomial.X : ℤ[X])}).IsMaximal ∧
      ¬IsDiscreteValuationRing (AdicCompletion (span {(Polynomial.X : ℤ[X])}) ℤ[X]) := by
  have hker : RingHom.ker (Polynomial.evalRingHom (0 : ℤ)) = span {(Polynomial.X : ℤ[X])} := by
    ext f
    rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  have hsurj : Function.Surjective (Polynomial.evalRingHom (0 : ℤ)) :=
    fun n ↦ ⟨Polynomial.C n, Polynomial.eval_C⟩
  let ev0 : AdicCompletion (span {(Polynomial.X : ℤ[X])}) ℤ[X] →+* ℤ :=
    ((RingHom.quotientKerEquivOfSurjective hsurj).toRingHom.comp
      (Ideal.quotEquivOfEq hker.symm).toRingHom).comp
      (AdicCompletion.evalOneₐ (span {(Polynomial.X : ℤ[X])})).toRingHom
  refine ⟨fun hmax ↦ ?_, fun hdvr ↦ ?_⟩
  · have hfield : IsField ℤ :=
      isField_of_ringEquiv
        ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj))
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmax)
    obtain ⟨b, hb⟩ := hfield.mul_inv_cancel (show (2 : ℤ) ≠ 0 by omega)
    omega
  · let _ : IsDiscreteValuationRing (AdicCompletion (span {(Polynomial.X : ℤ[X])}) ℤ[X]) := hdvr
    let B := AdicCompletion (span {(Polynomial.X : ℤ[X])}) ℤ[X]
    let xHat : B := AdicCompletion.of (span {(Polynomial.X : ℤ[X])}) ℤ[X] Polynomial.X
    rcases ValuationRing.dvd_total (2 : B) xHat with ⟨y, hy⟩ | ⟨y, hy⟩
    · have h2 := congrArg (AdicCompletion.evalₐ (span {(Polynomial.X : ℤ[X])}) 2) hy
      rw [AdicCompletion.evalₐ_of, map_mul, map_ofNat] at h2
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
        (AdicCompletion.evalₐ (span {(Polynomial.X : ℤ[X])}) 2 y)
      rw [← hp, ← map_ofNat (Ideal.Quotient.mk ((span {(Polynomial.X : ℤ[X])}) ^ 2)) 2,
        ← map_mul] at h2
      have hmem : Polynomial.X - 2 * p ∈ (span {(Polynomial.X : ℤ[X])}) ^ 2 :=
        Ideal.Quotient.eq.mp h2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hcoeff := congrArg (fun f : ℤ[X] ↦ f.coeff 1) hq
      have hsq_coeff : (Polynomial.X ^ 2 * q).coeff 1 = 0 := by
        rw [pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
      rw [hsq_coeff, Polynomial.coeff_sub, Polynomial.coeff_X_one,
        Polynomial.coeff_ofNat_mul] at hcoeff
      omega
    · have h1 := congrArg ev0 hy
      have hx0 : ev0 xHat = 0 := by
        simp only [ev0, xHat, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AdicCompletion.evalOneₐ_of]
        have hmemX : (Polynomial.X : ℤ[X]) ∈ span {(Polynomial.X : ℤ[X])} :=
          Ideal.mem_span_singleton_self _
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmemX, map_zero, map_zero]
      rw [map_ofNat, map_mul, hx0, zero_mul] at h1
      omega

/-- Sharpness counterexample 2: dropping `ξ ≠ 0` while keeping `(ξ)` maximal fails on `A = ℚ`,
`ξ = 0`, whose completion is isomorphic to `ℚ` (a field, hence not a DVR). -/
theorem not_isDiscreteValuationRing_adicCompletion_ratZero :
    (span {(0 : ℚ)}).IsMaximal ∧
      ¬∃ (_ : IsDomain (AdicCompletion (span {(0 : ℚ)}) ℚ)),
        IsDiscreteValuationRing (AdicCompletion (span {(0 : ℚ)}) ℚ) := by
  have hbot : span {(0 : ℚ)} = ⊥ := Ideal.span_singleton_zero
  refine ⟨hbot ▸ Ideal.bot_isMaximal, ?_⟩
  rintro ⟨_, hdvr⟩
  let _ : IsDiscreteValuationRing (AdicCompletion (span {(0 : ℚ)}) ℚ) := hdvr
  have _ : IsAdicComplete (span {(0 : ℚ)}) ℚ := by
    rw [hbot]
    infer_instance
  have hfield : IsField (AdicCompletion (span {(0 : ℚ)}) ℚ) :=
    isField_of_ringEquiv (AdicCompletion.ofAlgEquiv (span {(0 : ℚ)})).toRingEquiv
      (Field.toIsField ℚ)
  exact IsDiscreteValuationRing.not_isField _ hfield

/-- Sharpness counterexample 3: weakening `∀ n, ξ ^ n ∉ (span {ξ}) ^ (n + 1)` to
`ξ ∉ (span {ξ}) ^ 2` while keeping `span {ξ}` maximal fails for `A = ZMod 8`, `ξ = 2`. -/
theorem not_isDomain_adicCompletion_zmod8_two :
    (span {(2 : ZMod 8)}).IsMaximal ∧
      (2 : ZMod 8) ∉ (span {(2 : ZMod 8)}) ^ 2 ∧
      ¬IsDomain (AdicCompletion (span {(2 : ZMod 8)}) (ZMod 8)) := by
  let cast2 : ZMod 8 →+* ZMod 2 := ZMod.castHom ⟨4, rfl⟩ (ZMod 2)
  have hsurj : Function.Surjective cast2 := ZMod.ringHom_surjective cast2
  have hker : RingHom.ker cast2 = span {(2 : ZMod 8)} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hval : (x.val : ZMod 2) = 0 := by
        calc (x.val : ZMod 2)
            = cast2 (x.val : ZMod 8) := (map_natCast cast2 x.val).symm
          _ = cast2 x := by rw [ZMod.natCast_zmod_val]
          _ = 0 := hx
      have hdvd : 2 ∣ x.val := (ZMod.natCast_eq_zero_iff x.val 2).mp hval
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(k : ZMod 8), ?_⟩
      calc x
          = (x.val : ZMod 8) := (ZMod.natCast_zmod_val x).symm
        _ = ((2 * k : ℕ) : ZMod 8) := by rw [hk]
        _ = 2 * (k : ZMod 8) := by
          push_cast
          rfl
    · have hcast2 : cast2 2 = 0 := by
        rw [show (2 : ZMod 8) = ((2 : ℕ) : ZMod 8) from rfl, map_natCast]
        exact ZMod.natCast_self 2
      rw [hc, map_mul, hcast2, zero_mul]
  have hmax : (span {(2 : ZMod 8)}).IsMaximal := by
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective _ hsurj
  have hnot_sq : (2 : ZMod 8) ∉ (span {(2 : ZMod 8)}) ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h4 : (4 : ZMod 8) = 0 := by
      calc (4 : ZMod 8)
          = 2 * (2 : ZMod 8) := by ring
        _ = 2 * ((2 : ZMod 8) ^ 2 * c) := congrArg (2 * ·) hc
        _ = (8 : ZMod 8) * c := by ring
        _ = 0 := by rw [show (8 : ZMod 8) = ((8 : ℕ) : ZMod 8) from rfl, ZMod.natCast_self 8,
            zero_mul]
    exact absurd (congrArg ZMod.val h4) (by change 4 ≠ 0; omega)
  refine ⟨hmax, hnot_sq, fun hdom ↦ ?_⟩
  let _ : IsDomain (AdicCompletion (span {(2 : ZMod 8)}) (ZMod 8)) := hdom
  let twoHat : AdicCompletion (span {(2 : ZMod 8)}) (ZMod 8) :=
    AdicCompletion.of (span {(2 : ZMod 8)}) (ZMod 8) 2
  have hne : twoHat ≠ 0 := by
    intro h0
    have hev := congrArg (AdicCompletion.evalₐ (span {(2 : ZMod 8)}) 2) h0
    rw [AdicCompletion.evalₐ_of, map_zero, Ideal.Quotient.eq_zero_iff_mem] at hev
    exact hnot_sq hev
  have hpow0 : twoHat ^ 3 = 0 := by
    have hpow_alg :
        twoHat ^ 3 = AdicCompletion.of (span {(2 : ZMod 8)}) (ZMod 8) ((2 : ZMod 8) ^ 3) :=
      (map_pow (algebraMap (ZMod 8) (AdicCompletion (span {(2 : ZMod 8)}) (ZMod 8))) 2 3).symm
    have h23 : (2 : ZMod 8) ^ 3 = 0 := by
      rw [show (2 : ZMod 8) ^ 3 = (8 : ZMod 8) by ring]
      exact ZMod.natCast_self 8
    rw [hpow_alg, h23, map_zero]
  exact hne (eq_zero_of_pow_eq_zero hpow0)

end ClassicalWitnessesAndSharpness

end PaperLib.FontaineTheory.DeRhamValuation
