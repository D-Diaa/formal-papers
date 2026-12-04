/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.Multiplicity
public import PaperLib.RingTheory.Gorenstein.MaximalCohenMacaulay
public import PaperLib.RingTheory.LocalRing.AnalyticallyReduced
public import PaperLib.RingTheory.Trace.ModuleTrace
public import TauCeti.RingTheory.Conductor

import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Module.SpanRank
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Ulrich Modules, `I`-Ulrich Modules, Normalization Colength, and One-Dimensional Rees Multiplicity

This module develops one-dimensional minimal reductions, regular parameter elements, Brennan–Herzog–
Ulrich modules (`Module.IsUlrich`), Dao–Maitra–Sridhar `I`-Ulrich modules (`Module.IsIdealUlrich`),
birational colength invariance, integral-closure contraction for analytically reduced local domains,
the one-dimensional Rees multiplicity theorem, and `I`-Ulrichness of both the normalization `Rbar`
and its conductor `𝔠 = TauCeti.Algebra.conductor R Rbar`.

## Main declarations

* `IsLocalRing.exists_span_singleton_isMinimalReduction`,
  `IsLocalRing.isSMulRegular_of_isMaximalPrimary_span_singleton`,
  `IsLocalRing.isMaximalPrimary_of_ne_bot_of_ne_top`.
* `Module.IsUlrich`, `Module.isUlrich_def`, `Module.isUlrich_iff`,
  `Module.isUlrich_iff_of_ringKrullDim_eq_one`, `Module.spanFinrank_le_hilbertCoeff_maximalIdeal`,
  `Module.isUlrich_iff_smul_maximalIdeal_eq_span_singleton`.
* `Module.IsIdealUlrich`, `Module.isIdealUlrich_def`, `Module.isIdealUlrich_iff`,
  `Module.isIdealUlrich_iff_smul_eq_span_singleton`,
  `Module.IsIdealUlrich.nonempty_linearEquiv_smul_top`,
  `Module.IsIdealUlrich.nonempty_linearEquiv_pow_smul_top`,
  `Ideal.IsReductionOn.isIdealUlrich_pow_of_ge`, `Ideal.exists_isIdealUlrich_pow`.
* `Ideal.comap_map_le_integralClosureIdeal_of_isIntegral`,
  `Ideal.integralClosureIdeal_eq_comap_map_of_isPrincipalIdealRing`,
  `IsLocalRing.IsAnalyticallyReduced.integralClosureIdeal_eq_comap_map`,
  `Algebra.length_quotient_span_singleton_eq_of_length_quotient_ne_top`,
  `IsLocalRing.IsAnalyticallyReduced.length_quotient_span_singleton_eq_integralClosure`,
  `IsLocalRing.IsAnalyticallyReduced.map_eq_map_span_singleton_of_isReductionOn`,
  `IsLocalRing.IsAnalyticallyReduced` multiplicity (`hilbertCoeff_adicFiltration_one_zero_eq_*`),
  `IsLocalRing.IsAnalyticallyReduced.rees_multiplicity_iff`,
  `IsLocalRing.IsAnalyticallyReduced.nonempty_linearEquiv_mul_integralClosure`,
  `IsLocalRing.IsAnalyticallyReduced.nonempty_linearEquiv_mul_conductor`,
  `IsLocalRing.IsAnalyticallyReduced.isIdealUlrich_integralClosure`,
  `IsLocalRing.IsAnalyticallyReduced.isIdealUlrich_conductor`.
* `Module.isUlrich_powerSeries_rat`, `Module.isUlrich_zmod_four_quotient_span_two`,
  `Module.not_isUlrich_zmod_four`.
-/

public section

open scoped nonZeroDivisors Pointwise TensorProduct

/-! ### 1. Principal minimal reductions and regular parameter elements in dimension `1` -/

section DimOneReductionsAndRegularity

namespace IsLocalRing

/-- Over a one-dimensional Noetherian local ring with infinite residue field, every `𝔪`-primary
ideal `I` admits a principal minimal reduction `Ideal.span {x}` with `x ∈ I`. -/
theorem exists_span_singleton_isMinimalReduction {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Infinite (ResidueField R)] (hdim : ringKrullDim R = 1) {I : Ideal R}
    (hI : IsMaximalPrimary I) :
    ∃ x ∈ I, (Ideal.span {x}).IsMinimalReduction I := by
  obtain ⟨rs, hrs_len, hrs_sop⟩ := exists_isListSystemOfParameters_of_ringKrullDim_eq (R := R) hdim
  obtain ⟨y, rfl⟩ : ∃ y : R, rs = [y] := by
    rcases rs with _ | ⟨y, _ | _⟩ <;> simp at hrs_len; exact ⟨y, rfl⟩
  have hy_prim : IsMaximalPrimary (Ideal.span {y}) := by
    have hset : Set.range ([y] : List R).get = {y} := Set.ext fun z ↦
      ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rw [isMaximalPrimary_iff, ← hset]; exact hrs_sop.1.2.1
  have hy_fin := length_quotient_ne_top_of_isMaximalPrimary hy_prim
  let k := (Module.length R (R ⧸ Ideal.span {y})).toNat
  have hle := spanFinrank_le_length_quotient_span_singleton (hI.pow (Nat.add_one_ne_zero k)) hy_prim
  rw [← ENat.natCast_toNat hy_fin] at hle
  obtain ⟨a, ha_mem, ha_prod⟩ := eakin_sathaye I 1 (Nat.le_add_left 1 k)
    (by rw [Nat.choose_one_right]; exact lt_of_le_of_lt (ENat.natCast_le_natCast.mp hle) (by omega))
  have hrange : Set.range a = {a 0} := Set.ext fun z ↦
    ⟨fun ⟨i, hi⟩ ↦ by rw [Fin.eq_zero i] at hi; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩
  have hred : (Ideal.span (Set.range a)).IsReductionOn I R := (Ideal.isReductionOn_ring_iff _ _).mpr
    ⟨Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ha_mem i), k, by simpa using ha_prod⟩
  have hmin := isMinimalReduction_of_span_fin_isReductionOn (d := 1) (by simpa using hdim) hI hred
  rw [hrange] at hmin; exact ⟨a 0, ha_mem 0, hmin⟩

/-- Over a Noetherian local ring `R`, if a module `M` has depth at least `1` and `Ideal.span {x}`
is `𝔪`-primary, then `x` is `M`-regular. -/
theorem isSMulRegular_of_isMaximalPrimary_span_singleton {R M : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Small R] [AddCommGroup M] [Module R M]
    (hdepth : 1 ≤ depth (ModuleCat.of R M)) {x : R}
    (hx : IsMaximalPrimary (Ideal.span {x})) : IsSMulRegular M x := by
  by_contra hnot
  have hmem : x ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_regular R M]; exact hnot
  obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hmem
  have hp_prime := (AssociatedPrimes.mem_iff.mp hp).isPrime
  have hrad_le := (Ideal.radical_mono ((Ideal.span_singleton_le_iff_mem p).mpr hxp)).trans_eq
    hp_prime.radical
  have hp_eq := le_antisymm (le_maximalIdeal hp_prime.ne_top) (isMaximalPrimary_iff.mp hx ▸ hrad_le)
  rw [depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes.mpr (hp_eq ▸ hp)] at hdepth
  exact absurd hdepth (by simp)

/-- Over a one-dimensional Noetherian local domain `R`, every nonzero proper ideal `I` is
`𝔪`-primary. -/
theorem isMaximalPrimary_of_ne_bot_of_ne_top {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] (hdim : ringKrullDim R = 1) {I : Ideal R} (h0 : I ≠ ⊥) (htop : I ≠ ⊤) :
    IsMaximalPrimary I := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  rw [isMaximalPrimary_iff_isArtinianRing_quotient htop]
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hfl := TauCeti.isFiniteLength_quotient_of_nonZeroDivisor_mem I haI
    (mem_nonZeroDivisors_of_ne_zero ha0)
  exact isArtinian_of_tower R (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).2

end IsLocalRing

end DimOneReductionsAndRegularity

/-! ### 2. Ulrich modules and `I`-Ulrich modules -/

section UlrichAndIdealUlrich

namespace Module

universe u v

/-- A module `M` over a commutative local ring `(R, 𝔪)` is **Ulrich** (in the sense of
Brennan–Herzog–Ulrich) if `M` is nontrivial, maximal Cohen–Macaulay, and there exists `d : ℕ` with
`ringKrullDim R = d` and `μ_R(M) = e_0(𝔪; M)`. -/
@[expose] def IsUlrich (R : Type u) [CommRing R] [IsLocalRing R] (M : Type v) [AddCommGroup M]
    [Module R M] [Small.{v} R] : Prop :=
  Nontrivial M ∧ IsMaximalCohenMacaulay R M ∧
    ∃ d : ℕ, ringKrullDim R = (d : ℕ) ∧
      ((⊤ : Submodule R M).spanFinrank : ℤ) =
        ((IsLocalRing.maximalIdeal R).adicFiltration M).hilbertCoeff d 0

lemma isUlrich_def (R : Type u) [CommRing R] [IsLocalRing R] (M : Type v) [AddCommGroup M]
    [Module R M] [Small.{v} R] :
    IsUlrich R M = (Nontrivial M ∧ IsMaximalCohenMacaulay R M ∧ ∃ d : ℕ, ringKrullDim R = (d : ℕ) ∧
      ((⊤ : Submodule R M).spanFinrank : ℤ) =
        ((IsLocalRing.maximalIdeal R).adicFiltration M).hilbertCoeff d 0) := rfl

@[grind =]
lemma isUlrich_iff (R : Type u) [CommRing R] [IsLocalRing R] (M : Type v) [AddCommGroup M]
    [Module R M] [Small.{v} R] :
    IsUlrich R M ↔ Nontrivial M ∧ IsMaximalCohenMacaulay R M ∧ ∃ d : ℕ, ringKrullDim R = (d : ℕ) ∧
      ((⊤ : Submodule R M).spanFinrank : ℤ) =
        ((IsLocalRing.maximalIdeal R).adicFiltration M).hilbertCoeff d 0 := Iff.rfl

/-- Over a local ring of Krull dimension `1`, `M` is Ulrich iff `M` is nontrivial, maximal
Cohen–Macaulay, and `μ_R(M) = e_0(𝔪; M)` at degree `1`. -/
theorem isUlrich_iff_of_ringKrullDim_eq_one {R : Type u} [CommRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) (M : Type v) [AddCommGroup M] [Module R M] [Small.{v} R] :
    IsUlrich R M ↔ Nontrivial M ∧ IsMaximalCohenMacaulay R M ∧
      ((⊤ : Submodule R M).spanFinrank : ℤ) =
        ((IsLocalRing.maximalIdeal R).adicFiltration M).hilbertCoeff 1 0 := by
  rw [isUlrich_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨1, by simpa using hdim, h⟩⟩
  rintro ⟨d, hd, hspan⟩
  have hd1 : d = 1 := ENat.natCast_inj.mp (WithBot.coe_inj.mp (by simpa [hdim] using hd.symm))
  rwa [hd1] at hspan

/-- An `R`-module `M` over a commutative local ring `(R, 𝔪)` is **`I`-Ulrich** (in the sense of
Dao–Maitra–Sridhar, 2021) for an ideal `I` in dimension `1` if `M` is nontrivial, maximal
Cohen–Macaulay, `I` is `𝔪`-primary, and `ℓ_R(M ⧸ I M) = e_0(I; M)`. -/
@[expose] def IsIdealUlrich (R : Type u) [CommRing R] [IsLocalRing R] (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] [Small.{v} R] : Prop :=
  Nontrivial M ∧ IsMaximalCohenMacaulay R M ∧ IsLocalRing.IsMaximalPrimary I ∧
    ((Module.length R (M ⧸ (I • (⊤ : Submodule R M)))).toNat : ℤ) =
      (I.adicFiltration M).hilbertCoeff 1 0

lemma isIdealUlrich_def (R : Type u) [CommRing R] [IsLocalRing R] (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] [Small.{v} R] :
    IsIdealUlrich R I M = (Nontrivial M ∧ IsMaximalCohenMacaulay R M ∧
      IsLocalRing.IsMaximalPrimary I ∧
      ((Module.length R (M ⧸ (I • (⊤ : Submodule R M)))).toNat : ℤ) =
        (I.adicFiltration M).hilbertCoeff 1 0) := rfl

@[grind =]
lemma isIdealUlrich_iff (R : Type u) [CommRing R] [IsLocalRing R] (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] [Small.{v} R] :
    IsIdealUlrich R I M ↔ Nontrivial M ∧ IsMaximalCohenMacaulay R M ∧
      IsLocalRing.IsMaximalPrimary I ∧
      ((Module.length R (M ⧸ (I • (⊤ : Submodule R M)))).toNat : ℤ) =
        (I.adicFiltration M).hilbertCoeff 1 0 := Iff.rfl

private lemma length_quotient_maximalIdeal_smul_top_eq_spanFinrank {R : Type u} [CommRing R]
    [IsLocalRing R] {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.length R (M ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M))) =
      ((⊤ : Submodule R M).spanFinrank : ℕ∞) := by
  let k := R ⧸ IsLocalRing.maximalIdeal R
  let _ : Field k := Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  have hmap : (IsLocalRing.maximalIdeal R • (⊤ : Submodule R ↥(⊤ : Submodule R M))).map
      (Submodule.topEquiv (R := R) (M := M)).toLinearMap =
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  let eQ := Submodule.Quotient.equiv _ _ (Submodule.topEquiv (R := R) (M := M)) hmap
  have : Module.Finite k (↥(⊤ : Submodule R M) ⧸
      (IsLocalRing.maximalIdeal R • (⊤ : Submodule R ↥(⊤ : Submodule R M)))) :=
    Module.Finite.of_restrictScalars_finite R _ _
  rw [← eQ.length_eq,
    Module.length_eq_of_surjective (S := R) (R := k) Ideal.Quotient.mk_surjective,
    Module.length_eq_finrank k,
    ← IsLocalRing.spanFinrank_eq_finrank_quotient (⊤ : Submodule R M) Module.Finite.fg_top]

private lemma length_quotient_pow_smul_ne_top_aux {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {I : Ideal R} (hI : IsLocalRing.IsMaximalPrimary I) (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] (n : ℕ) :
    Module.length R (M ⧸ (I ^ n • (⊤ : Submodule R M))) ≠ ⊤ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero, one_smul]
    have : Subsingleton (M ⧸ (⊤ : Submodule R M)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    simp
  · exact Module.length_ne_top_iff.mpr <|
      (I ^ n).isFiniteLength_quotient_smul_top_of_isMaximal_radical
        (IsLocalRing.isMaximalPrimary_iff.mp (hI.pow hn) ▸ IsLocalRing.maximalIdeal.isMaximal R) M

private lemma length_quotient_smul_ne_top_aux {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {I : Ideal R} (hI : IsLocalRing.IsMaximalPrimary I) (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.length R (M ⧸ (I • (⊤ : Submodule R M))) ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_smul_top_of_isMaximal_radical
    (IsLocalRing.isMaximalPrimary_iff.mp hI ▸ IsLocalRing.maximalIdeal.isMaximal R) M)

private lemma isReductionOn_module_of_ring {R : Type u} [CommRing R] {J I : Ideal R}
    (h : J.IsReductionOn I R) (M : Type v) [AddCommGroup M] [Module R M] : J.IsReductionOn I M := by
  obtain ⟨hJI, n, hn⟩ := (Ideal.isReductionOn_ring_iff J I).mp h
  exact (Ideal.isReductionOn_iff J I M).mpr ⟨hJI, n, by rw [← mul_smul, hn]⟩

private lemma isSMulRegular_of_isMaximalCohenMacaulay_of_isReductionOn {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (hdim : ringKrullDim R = 1) {I : Ideal R}
    (hI : IsLocalRing.IsMaximalPrimary I) {x : R} (hred : (Ideal.span {x}).IsReductionOn I R)
    {M : Type v} [AddCommGroup M] [Module R M] [Small.{v} R] (hMCM : IsMaximalCohenMacaulay R M) :
    IsSMulRegular M x := by
  have hle := hMCM.ringKrullDim_le_depth; rw [hdim] at hle
  exact IsLocalRing.isSMulRegular_of_isMaximalPrimary_span_singleton (WithBot.coe_le_coe.mp hle)
    (IsLocalRing.isMaximalPrimary_of_isReductionOn hI hred)

private lemma length_quotient_smul_top_eq_of_isReductionOn {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (hdim : ringKrullDim R = 1) {I : Ideal R}
    (hI : IsLocalRing.IsMaximalPrimary I) {x : R} (hred : (Ideal.span {x}).IsReductionOn I R)
    {M : Type v} [AddCommGroup M] [Module R M] [Small.{v} R] (hMCM : IsMaximalCohenMacaulay R M) :
    (I.adicFiltration M).hilbertCoeff 1 0 =
      ((Module.length R (M ⧸ (x • (⊤ : Submodule R M)))).toNat : ℤ) := by
  have : Module.Finite R M := hMCM.finite
  have hMx : Module.length R (M ⧸ (x • (⊤ : Submodule R M))) ≠ ⊤ := by
    rw [← Submodule.ideal_span_singleton_smul]
    exact length_quotient_smul_ne_top_aux (IsLocalRing.isMaximalPrimary_of_isReductionOn hI hred) M
  exact (isReductionOn_module_of_ring hred M).hilbertCoeff_adicFiltration_one_zero
    (isSMulRegular_of_isMaximalCohenMacaulay_of_isReductionOn hdim hI hred hMCM) hMx
    (length_quotient_pow_smul_ne_top_aux hI M)

private lemma eq_of_le_of_length_quotient_eq {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {P Q : Submodule R M} (hPQ : P ≤ Q) (hP : Module.length R (M ⧸ P) ≠ ⊤)
    (hlen : Module.length R (M ⧸ Q) = Module.length R (M ⧸ P)) : Q = P := by
  have hadd := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add hPQ
  rw [hlen] at hadd
  have hadd' : Module.length R (↥Q ⧸ P.comap Q.subtype) + Module.length R (M ⧸ P) =
      0 + Module.length R (M ⧸ P) := by rw [zero_add]; exact hadd.symm
  have h0 : Module.length R (↥Q ⧸ P.comap Q.subtype) = 0 := WithTop.add_right_cancel hP hadd'
  have hsub : Subsingleton (↥Q ⧸ P.comap Q.subtype) := Module.length_eq_zero_iff.mp h0
  refine le_antisymm (fun m hm ↦ ?_) hPQ
  have hmk : Submodule.Quotient.mk (p := P.comap Q.subtype) ⟨m, hm⟩ = 0 := Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero (P.comap Q.subtype)).mp hmk

/-- **One-dimensional `I`-Ulrich characterization** (Dao–Maitra–Sridhar): over a one-dimensional
Noetherian local ring `R`, for an `𝔪`-primary ideal `I` with principal reduction `Ideal.span {x}`
on `R` and any nontrivial maximal Cohen–Macaulay module `M`, `M` is `I`-Ulrich if and only if
`I • ⊤ = x • ⊤` on `M`. -/
theorem isIdealUlrich_iff_smul_eq_span_singleton {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hdim : ringKrullDim R = 1) {I : Ideal R}
    (hI : IsLocalRing.IsMaximalPrimary I) {x : R} (hred : (Ideal.span {x}).IsReductionOn I R)
    {M : Type v} [AddCommGroup M] [Module R M] [Small.{v} R] [Nontrivial M]
    (hMCM : IsMaximalCohenMacaulay R M) :
    IsIdealUlrich R I M ↔ I • (⊤ : Submodule R M) = x • (⊤ : Submodule R M) := by
  have : Module.Finite R M := hMCM.finite
  have hle : x • (⊤ : Submodule R M) ≤ I • (⊤ : Submodule R M) := by
    rw [← Submodule.ideal_span_singleton_smul]; exact Submodule.smul_mono_left hred.le
  have hMx : Module.length R (M ⧸ (x • (⊤ : Submodule R M))) ≠ ⊤ := by
    rw [← Submodule.ideal_span_singleton_smul]
    exact length_quotient_smul_ne_top_aux (IsLocalRing.isMaximalPrimary_of_isReductionOn hI hred) M
  have hMI : Module.length R (M ⧸ (I • (⊤ : Submodule R M))) ≠ ⊤ :=
    length_quotient_smul_ne_top_aux hI M
  rw [isIdealUlrich_iff, length_quotient_smul_top_eq_of_isReductionOn hdim hI hred hMCM]
  refine ⟨fun ⟨_, _, _, hlen⟩ ↦ ?_, fun heq ↦ ⟨inferInstance, hMCM, hI, by rw [heq]⟩⟩
  refine eq_of_le_of_length_quotient_eq hle hMx ?_
  rw [← ENat.natCast_toNat hMI, ← ENat.natCast_toNat hMx, Int.ofNat.inj hlen]

/-- **Generator-multiplicity inequality in dimension `1`**: over a one-dimensional Noetherian local
ring `R` with no cardinality assumption on `ResidueField R`, every maximal Cohen–Macaulay module
`M` satisfies `μ_R(M) ≤ e_0(𝔪; M)`. -/
theorem spanFinrank_le_hilbertCoeff_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hdim : ringKrullDim R = 1) {M : Type v} [AddCommGroup M] [Module R M]
    [Small.{v} R] (hMCM : IsMaximalCohenMacaulay R M) :
    ((⊤ : Submodule R M).spanFinrank : ℤ) ≤
      ((IsLocalRing.maximalIdeal R).adicFiltration M).hilbertCoeff 1 0 := by
  have : Module.Finite R M := hMCM.finite
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  let S := IsLocalRing.NagataExtension R
  have hmax : (IsLocalRing.maximalIdeal R).map (algebraMap R S) = IsLocalRing.maximalIdeal S :=
    (IsLocalRing.maximalIdeal_nagataExtension R).symm
  have hdepth_ne : IsLocalRing.depth (ModuleCat.of R M) ≠ 0 := by
    have hle := hMCM.ringKrullDim_le_depth; rw [hdim] at hle
    exact Order.one_le_iff_ne_zero.mp (WithBot.coe_le_coe.mp hle)
  obtain ⟨r, hr_max, hr_reg⟩ := IsLocalRing.exists_isSMulRegular_of_depth_ne_zero hdepth_ne
  obtain ⟨rs, hrs_len, hrs_sop⟩ :=
    IsLocalRing.exists_isListSystemOfParameters_of_ringKrullDim_eq (R := R) hdim
  obtain ⟨y, rfl⟩ : ∃ y : R, rs = [y] := by
    rcases rs with _ | ⟨y, _ | _⟩ <;> simp at hrs_len; exact ⟨y, rfl⟩
  have hy_prim : IsLocalRing.IsMaximalPrimary (Ideal.span {y}) := by
    have hset : Set.range ([y] : List R).get = {y} := by
      ext z; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rw [IsLocalRing.isMaximalPrimary_iff, ← hset]; exact hrs_sop.1.2.1
  have hy_fin : Module.length R (R ⧸ Ideal.span {y}) ≠ ⊤ :=
    IsLocalRing.length_quotient_ne_top_of_isMaximalPrimary hy_prim
  let L_y := (Module.length R (R ⧸ Ideal.span {y})).toNat
  let h := L_y + 1
  have hspan_S : ((IsLocalRing.maximalIdeal S) ^ h).spanFinrank < Nat.choose (h + 1) 1 := by
    have hbound_R := IsLocalRing.spanFinrank_le_length_quotient_span_singleton
      ((IsLocalRing.isMaximalPrimary_maximalIdeal R).pow (Nat.succ_ne_zero L_y)) hy_prim
    rw [← ENat.natCast_toNat hy_fin] at hbound_R
    have hle_Ly : (IsLocalRing.maximalIdeal R ^ h).spanFinrank ≤ L_y :=
      ENat.natCast_le_natCast.mp hbound_R
    obtain ⟨gen, hgen⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
      (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R ^ h)) _).mp le_rfl
    have hS_pow : IsLocalRing.maximalIdeal S ^ h =
        Ideal.span (Set.range (algebraMap R S ∘ gen)) := by
      calc IsLocalRing.maximalIdeal S ^ h
          = (IsLocalRing.maximalIdeal R ^ h).map (algebraMap R S) := by
            rw [← hmax, Ideal.map_pow]
        _ = (Ideal.span (Set.range gen)).map (algebraMap R S) := congrArg _ hgen.symm
        _ = Ideal.span (Set.range (algebraMap R S ∘ gen)) := by rw [Ideal.map_span, Set.range_comp]
    have hle_S : (IsLocalRing.maximalIdeal S ^ h).spanFinrank ≤
        (IsLocalRing.maximalIdeal R ^ h).spanFinrank :=
      (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
        (IsNoetherian.noetherian _) _).mpr ⟨algebraMap R S ∘ gen, hS_pow.symm⟩
    rw [Nat.choose_one_right]
    exact lt_of_le_of_lt (hle_S.trans hle_Ly) (by dsimp only [h]; omega)
  obtain ⟨a, ha_mem, ha_prod⟩ :=
    IsLocalRing.eakin_sathaye (IsLocalRing.maximalIdeal S) 1 (Nat.le_add_left 1 L_y) hspan_S
  let x : S := a 0
  have hrange_a : Ideal.span (Set.range a) = Ideal.span {x} := by congr 1; ext z; simp [x, eq_comm]
  rw [hrange_a] at ha_prod
  let N := S ⊗[R] M
  have hfin_M := length_quotient_pow_smul_ne_top_aux
    (IsLocalRing.isMaximalPrimary_maximalIdeal R) M
  have hlen_N_eq : ∀ n : ℕ,
      Module.length S (N ⧸ (IsLocalRing.maximalIdeal S ^ n • (⊤ : Submodule S N))) =
        Module.length R (M ⧸ (IsLocalRing.maximalIdeal R ^ n • (⊤ : Submodule R M))) := fun n ↦ by
    rw [← hmax, ← Ideal.map_pow, (IsLocalRing.baseChangeQuotientSMulEquiv (M := M)
      (IsLocalRing.maximalIdeal R ^ n)).length_eq]
    exact IsLocalRing.length_baseChange_eq_of_map_maximalIdeal_eq hmax (hfin_M n)
  have hfin_N := fun n ↦ (hlen_N_eq n).trans_ne (hfin_M n)
  have hx_reg_N : IsSMulRegular N x := by
    have hpow_le : IsLocalRing.maximalIdeal S ^ h ≤ Ideal.span {x} := ha_prod ▸ Ideal.mul_le_left
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (by
      rw [map_pow]; exact hpow_le (Ideal.pow_mem_pow (hmax ▸ Ideal.mem_map_of_mem _ hr_max) h) :
      algebraMap R S (r ^ h) ∈ Ideal.span {x})
    have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
      (LinearMap.lsmul R M (r ^ h)) (hr_reg.pow h)
    have hact : ∀ z : N, (LinearMap.lsmul R M (r ^ h)).lTensor S z =
        (algebraMap R S (r ^ h)) • z := fun z ↦ TensorProduct.inductionOn z
      (fun s m ↦ by
        change s ⊗ₜ[R] ((r ^ h) • m) = (algebraMap R S (r ^ h)) • (s ⊗ₜ[R] m)
        rw [TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def, TensorProduct.smul_tmul])
      (fun _ _ hw₁ hw₂ ↦ by rw [map_add, smul_add, hw₁, hw₂])
    intro z₁ z₂ hz
    refine hinj ?_
    rw [hact z₁, hact z₂]
    change (algebraMap R S (r ^ h)) • z₁ = (algebraMap R S (r ^ h)) • z₂
    rw [hu, mul_comm x u, mul_smul, mul_smul]; exact congrArg (u • ·) hz
  have hx_red_N : (Ideal.span {x}).IsReductionOn (IsLocalRing.maximalIdeal S) N :=
    (Ideal.isReductionOn_iff _ _ _).mpr ⟨(Ideal.span_singleton_le_iff_mem _).mpr (ha_mem 0), h - 1,
      by rw [show h - 1 + 1 = h by omega, ← mul_smul, ha_prod]⟩
  have hNx_fin : Module.length S (N ⧸ (x • (⊤ : Submodule S N))) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin_N h) (TauCeti.length_quotient_anti <| by
      rw [← ha_prod, mul_smul, Submodule.ideal_span_singleton_smul]; exact smul_mono_right x le_top)
  have hHC_S := hx_red_N.hasHilbertCoeffs_adicFiltration_one hx_reg_N hNx_fin hfin_N
  let L_S : ℤ := (Module.length S (N ⧸ (x • (⊤ : Submodule S N)))).toNat
  let r_S := (Ideal.span {x}).reductionNumberOn (IsLocalRing.maximalIdeal S) N
  let Lr_S : ℤ := (Module.length S
    (N ⧸ (IsLocalRing.maximalIdeal S ^ r_S • (⊤ : Submodule S N)))).toNat
  have hHC_M : ((IsLocalRing.maximalIdeal R).adicFiltration M).HasHilbertCoeffs 1
      (fun i ↦ if i = 0 then L_S else (r_S : ℤ) * L_S - Lr_S) := by
    rw [Ideal.Filtration.hasHilbertCoeffs_iff]
    obtain ⟨_, N₀, hN₀⟩ := (Ideal.Filtration.hasHilbertCoeffs_iff _ _ _).mp hHC_S
    refine ⟨fun n ↦ by rw [Ideal.adicFiltration_N]; exact hfin_M (n + 1), N₀, fun n hn ↦ ?_⟩
    have hnS := hN₀ n hn; rw [Ideal.adicFiltration_N] at hnS ⊢; rwa [← hlen_N_eq (n + 1)]
  have he0_eq : ((IsLocalRing.maximalIdeal R).adicFiltration M).hilbertCoeff 1 0 = L_S := by
    simpa only [↓reduceIte] using hHC_M.hilbertCoeff_eq (Nat.zero_le 1)
  have hlen_le : Module.length S (N ⧸ (IsLocalRing.maximalIdeal S • (⊤ : Submodule S N))) ≤
      Module.length S (N ⧸ (x • (⊤ : Submodule S N))) := TauCeti.length_quotient_anti <| by
    rw [← Submodule.ideal_span_singleton_smul]
    exact Submodule.smul_mono_left ((Ideal.span_singleton_le_iff_mem _).mpr (ha_mem 0))
  have h1 := hlen_N_eq 1; rw [pow_one, pow_one] at h1
  rw [h1, length_quotient_maximalIdeal_smul_top_eq_spanFinrank,
    ← ENat.natCast_toNat hNx_fin] at hlen_le
  rw [he0_eq]; exact Int.ofNat_le.mpr (ENat.natCast_le_natCast.mp hlen_le)

/-- **One-dimensional Ulrich characterization** (Brennan–Herzog–Ulrich): over a one-dimensional
Noetherian local ring `R`, if `Ideal.span {x}` is a reduction of `maximalIdeal R` on `R`, then a
nontrivial maximal Cohen–Macaulay module `M` is Ulrich if and only if `𝔪 M = x M`. -/
theorem isUlrich_iff_smul_maximalIdeal_eq_span_singleton {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hdim : ringKrullDim R = 1) {x : R}
    (hred : (Ideal.span {x}).IsReductionOn (IsLocalRing.maximalIdeal R) R) {M : Type v}
    [AddCommGroup M] [Module R M] [Small.{v} R] [Nontrivial M]
    (hMCM : IsMaximalCohenMacaulay R M) :
    IsUlrich R M ↔
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) = x • (⊤ : Submodule R M) := by
  have : Module.Finite R M := hMCM.finite
  rw [isUlrich_iff_of_ringKrullDim_eq_one hdim M,
    ← isIdealUlrich_iff_smul_eq_span_singleton hdim
      (IsLocalRing.isMaximalPrimary_maximalIdeal R) hred hMCM,
    isIdealUlrich_iff, length_quotient_maximalIdeal_smul_top_eq_spanFinrank, ENat.toNat_natCast]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, IsLocalRing.isMaximalPrimary_maximalIdeal R, h3⟩,
    fun ⟨h1, h2, _, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- If `M` is `I`-Ulrich over a one-dimensional Noetherian local ring `R` and `I` admits a
principal reduction `Ideal.span {x}` on `R`, then `I • ⊤ ≃ₗ[R] M`. -/
theorem IsIdealUlrich.nonempty_linearEquiv_smul_top {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hdim : ringKrullDim R = 1) {I : Ideal R} {x : R}
    (hred : (Ideal.span {x}).IsReductionOn I R) {M : Type v} [AddCommGroup M] [Module R M]
    [Small.{v} R] (hU : IsIdealUlrich R I M) : Nonempty (↥(I • (⊤ : Submodule R M)) ≃ₗ[R] M) := by
  have : Nontrivial M := hU.1
  exact ⟨((LinearEquiv.ofInjective (LinearMap.lsmul R M x)
    (isSMulRegular_of_isMaximalCohenMacaulay_of_isReductionOn hdim hU.2.2.1 hred hU.2.1)).trans
    (LinearEquiv.ofEq _ _ (by
      rw [TauCeti.range_lsmul_eq_smul_top,
        (isIdealUlrich_iff_smul_eq_span_singleton hdim hU.2.2.1 hred hU.2.1).mp hU]))).symm⟩

/-- If `M` is `I`-Ulrich over a one-dimensional Noetherian local ring `R` and `I` admits a
principal reduction `Ideal.span {x}` on `R`, then `(I ^ n) • ⊤ ≃ₗ[R] M` for every `n : ℕ`. -/
theorem IsIdealUlrich.nonempty_linearEquiv_pow_smul_top {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hdim : ringKrullDim R = 1) {I : Ideal R} {x : R}
    (hred : (Ideal.span {x}).IsReductionOn I R) {M : Type v} [AddCommGroup M] [Module R M]
    [Small.{v} R] (hU : IsIdealUlrich R I M) (n : ℕ) :
    Nonempty (↥((I ^ n) • (⊤ : Submodule R M)) ≃ₗ[R] M) := by
  have : Nontrivial M := hU.1
  have hx_reg := isSMulRegular_of_isMaximalCohenMacaulay_of_isReductionOn hdim hU.2.2.1 hred hU.2.1
  have hsmul1 := (isIdealUlrich_iff_smul_eq_span_singleton hdim hU.2.2.1 hred hU.2.1).mp hU
  have hpow : ∀ k : ℕ, (I ^ k) • (⊤ : Submodule R M) = (x ^ k) • (⊤ : Submodule R M) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ih, ← Submodule.ideal_span_singleton_smul (x ^ k), ← mul_smul,
        mul_comm I, mul_smul, hsmul1, Submodule.ideal_span_singleton_smul, ← mul_smul, pow_succ]
  exact ⟨((LinearEquiv.ofInjective (LinearMap.lsmul R M (x ^ n)) (hx_reg.pow n)).trans
    (LinearEquiv.ofEq _ _ (by rw [TauCeti.range_lsmul_eq_smul_top, hpow n]))).symm⟩

end Module

namespace Ideal

/-- Over a one-dimensional Noetherian local domain `R`, if `I` is `𝔪`-primary with principal
reduction `Ideal.span {x}` on `R`, then for every `n ≥ (Ideal.span {x}).reductionNumberOn I R`,
the power `I ^ n` (as an `R`-module) is `I`-Ulrich. -/
theorem IsReductionOn.isIdealUlrich_pow_of_ge {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] (hdim : ringKrullDim R = 1) {I : Ideal R}
    (hI : IsLocalRing.IsMaximalPrimary I) {x : R} (hred : (Ideal.span {x}).IsReductionOn I R)
    {n : ℕ} (hn : (Ideal.span {x}).reductionNumberOn I R ≤ n) :
    Module.IsIdealUlrich R I ↥(I ^ n) := by
  have hm_ne : IsLocalRing.maximalIdeal R ≠ ⊥ := fun hbot ↦ by
    let _ : Field R := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot).toField
    exact zero_ne_one ((ringKrullDim_eq_zero_of_isField (Field.toIsField R)).symm.trans hdim)
  have hIn_ne : I ^ n ≠ ⊥ := fun hbot ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [pow_zero, Ideal.one_eq_top] at hbot; exact absurd hbot top_ne_bot
    · have hrad := IsLocalRing.isMaximalPrimary_iff.mp (hI.pow hn0)
      rw [hbot, (Ideal.isPrime_bot (α := R)).radical] at hrad; exact hm_ne hrad.symm
  have hIn_nt : Nontrivial ↥(I ^ n) := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIn_ne
    exact ⟨⟨⟨a, ha⟩, 0, fun h ↦ ha0 (congrArg Subtype.val h)⟩⟩
  have : Module.Finite R ↥(I ^ n) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  obtain ⟨r, hr_max, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_ne
  have h1 : 1 ≤ IsLocalRing.depth (ModuleCat.of R ↥(I ^ n)) := Order.one_le_iff_ne_zero.mpr fun h0 ↦
    let hass := IsLocalRing.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes.mp h0
    let hmem : r ∈ ⋃ p ∈ associatedPrimes R ↥(I ^ n), (p : Set R) := Set.mem_biUnion hass hr_max
    (biUnion_associatedPrimes_eq_compl_regular R ↥(I ^ n) ▸ hmem)
      fun _ _ hab ↦ Subtype.ext (mul_left_cancel₀ hr0 (congrArg Subtype.val hab))
  rw [Module.isIdealUlrich_iff_smul_eq_span_singleton hdim hI hred
    ⟨inferInstance, by rw [hdim]; exact WithBot.coe_le_coe.mpr h1⟩]
  have hred_n : Ideal.span {x} * I ^ n = I ^ (n + 1) := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      Ideal.IsReductionOn.smul_pow_eq_of_ge hred.reductionNumberOn_spec hn
  apply Submodule.map_injective_of_injective (I ^ n).injective_subtype
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype,
    Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_subtype,
    ← Submodule.ideal_span_singleton_smul, smul_eq_mul, smul_eq_mul, ← pow_succ', hred_n]

/-- Over a one-dimensional Noetherian local domain `R` with infinite residue field, for every
`𝔪`-primary ideal `I` there exists `N : ℕ` such that `I ^ n` is `I`-Ulrich for all `n ≥ N`. -/
theorem exists_isIdealUlrich_pow {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [Infinite (IsLocalRing.ResidueField R)] (hdim : ringKrullDim R = 1)
    {I : Ideal R} (hI : IsLocalRing.IsMaximalPrimary I) :
    ∃ N : ℕ, ∀ n ≥ N, Module.IsIdealUlrich R I ↥(I ^ n) := by
  obtain ⟨x, _, hmin⟩ := IsLocalRing.exists_span_singleton_isMinimalReduction hdim hI
  exact ⟨(Ideal.span {x}).reductionNumberOn I R,
    fun _ hn ↦ hmin.isReductionOn.isIdealUlrich_pow_of_ge hdim hI hn⟩

end Ideal

end UlrichAndIdealUlrich

/-! ### 3. Integral closure contraction, birational colength, normalization & conductor
`I`-Ulrichness, and 1D Rees multiplicity theorem -/

section NormalizationReesAndConductor

namespace Ideal

/-- For an integral extension `R → S` of commutative rings with injective `algebraMap R S`, the
contraction `(I.map (algebraMap R S)).comap (algebraMap R S)` lies in `I.integralClosureIdeal`. -/
theorem comap_map_le_integralClosureIdeal_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S))
    (I : Ideal R) :
    (I.map (algebraMap R S)).comap (algebraMap R S) ≤ I.integralClosureIdeal := by
  classical
  intro x hx
  rw [Ideal.mem_comap] at hx
  have hfg_S : ∃ (n : ℕ) (s : Fin n → S) (a : Fin n → R),
      (∀ i, a i ∈ I) ∧ algebraMap R S x = ∑ i, s i * algebraMap R S (a i) :=
    Submodule.span_induction
      (fun _ ⟨a, haI, hxa⟩ ↦ ⟨1, fun _ ↦ 1, fun _ ↦ a, fun _ ↦ haI, by simp [hxa]⟩)
      ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
      (fun _ _ _ _ ⟨n₁, s₁, a₁, ha₁, h₁⟩ ⟨n₂, s₂, a₂, ha₂, h₂⟩ ↦
        ⟨n₁ + n₂, Fin.append s₁ s₂, Fin.append a₁ a₂,
          Fin.addCases (fun j ↦ by simpa [Fin.append_left] using ha₁ j)
            (fun j ↦ by simpa [Fin.append_right] using ha₂ j),
          by rw [h₁, h₂, Fin.sum_univ_add]; congr 1 <;>
               exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.append_left, Fin.append_right]⟩)
      (fun c _ _ ⟨n, s, a, ha, h⟩ ↦ ⟨n, fun i ↦ c * s i, a, ha, by
        rw [smul_eq_mul, h, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩) hx
  obtain ⟨n, s, a, haI, hx_eq⟩ := hfg_S
  let T : Subalgebra R S := Algebra.adjoin R (Set.range s)
  have : Module.Finite R T := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range s)
    (fun y _ ↦ Algebra.IsIntegral.isIntegral y)
  let ι : Polynomial R →ₐ[R] Polynomial S := Polynomial.mapAlgHom (Algebra.ofId R S)
  have hι_inj : Function.Injective ι := Polynomial.map_injective (algebraMap R S) hinj
  let _ : Algebra (reesAlgebra I) (Polynomial S) :=
    (ι.toRingHom.comp (reesAlgebra I).val.toRingHom).toAlgebra
  have hsc : ∀ (p : reesAlgebra I) (q : Polynomial S), p • q = ι p.1 * q := fun _ _ ↦ rfl
  let M : Submodule (reesAlgebra I) (Polynomial S) :=
    Submodule.span (reesAlgebra I) (Polynomial.C '' (T : Set S))
  have hM_fg : M.FG := by
    obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := T)
    refine ⟨Finset.univ.image fun j : Fin m ↦ Polynomial.C (g j : S), le_antisymm ?_ ?_⟩
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Submodule.span_le]
      rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨(g j : S), (g j).2, rfl⟩
    · rw [Submodule.span_le]; rintro _ ⟨t, ht, rfl⟩
      refine Submodule.span_induction (p := fun (u : T) _ ↦
          Polynomial.C (u : S) ∈ Submodule.span (reesAlgebra I)
            (Finset.univ.image fun j : Fin m ↦ Polynomial.C (g j : S) : Set (Polynomial S)))
        (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span (by simp)) (by simp)
        (fun u v _ _ hu hv ↦ by
          change Polynomial.C ((u : S) + (v : S)) ∈ _; rw [map_add]; exact add_mem hu hv)
        (fun r u _ hu ↦ by
          change Polynomial.C (r • (u : S)) ∈ _; rw [Algebra.smul_def, map_mul]
          have hr_mem : Polynomial.C r ∈ reesAlgebra I := fun k ↦ by
            rcases eq_or_ne k 0 with rfl | hk <;> simp [Polynomial.coeff_C, *]
          have hsmul : (⟨Polynomial.C r, hr_mem⟩ : reesAlgebra I) • Polynomial.C (u : S) =
              Polynomial.C (algebraMap R S r) * Polynomial.C (u : S) := by rw [hsc]; simp [ι]
          rw [← hsmul]; exact Submodule.smul_mem _ _ hu) (hg.symm ▸ Submodule.mem_top : ⟨t, ht⟩ ∈ _)
  have h1_mem : (1 : Polynomial S) ∈ M :=
    Submodule.subset_span ⟨1, T.one_mem, map_one Polynomial.C⟩
  have hM_mul : ∀ y ∈ M, ι (Polynomial.monomial 1 x) * y ∈ M := fun y hy ↦ by
    have hmon_x : ι (Polynomial.monomial 1 x) = ∑ i : Fin n,
        (⟨Polynomial.monomial 1 (a i),
          reesAlgebra.monomial_mem.mpr (by simpa only [pow_one] using haI i)⟩ :
            reesAlgebra I) • Polynomial.C (s i) := by
      change Polynomial.map (algebraMap R S) (Polynomial.monomial 1 x) = _
      rw [Polynomial.map_monomial, hx_eq, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsc]; change Polynomial.monomial 1 (s i * algebraMap R S (a i)) =
        Polynomial.map (algebraMap R S) (Polynomial.monomial 1 (a i)) * Polynomial.C (s i)
      rw [Polynomial.map_monomial, Polynomial.monomial_mul_C, mul_comm]
    refine Submodule.span_induction (p := fun z _ ↦ ι (Polynomial.monomial 1 x) * z ∈ M)
      ?_ (by simp) (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact add_mem hu hv)
      (fun p u _ hu ↦ by
        rw [show ι (Polynomial.monomial 1 x) * (p • u) = p • (ι (Polynomial.monomial 1 x) * u) by
          rw [hsc, hsc, mul_left_comm]]
        exact M.smul_mem p hu) hy
    rintro _ ⟨t, ht, rfl⟩
    rw [hmon_x, Finset.sum_mul]; refine Submodule.sum_mem M fun i _ ↦ ?_
    rw [hsc, mul_assoc, ← map_mul, ← hsc]
    exact M.smul_mem _ (Submodule.subset_span
      ⟨s i * t, T.mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) ht, rfl⟩)
  let φ : Module.End (reesAlgebra I) M :=
    { toFun := fun y ↦ ⟨ι (Polynomial.monomial 1 x) * y.1, hM_mul y.1 y.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun p u ↦ Subtype.ext (by
        change ι (Polynomial.monomial 1 x) * (p • u.1) = p • (ι (Polynomial.monomial 1 x) * u.1)
        rw [hsc, hsc, mul_left_comm]) }
  have : Module.Finite (reesAlgebra I) M := Module.Finite.iff_fg.mpr hM_fg
  obtain ⟨P, hPmonic, hPφ⟩ := Algebra.IsIntegral.isIntegral (R := reesAlgebra I) φ
  rw [mem_integralClosureIdeal_iff]
  refine ⟨P, hPmonic, hι_inj ?_⟩
  rw [map_zero]
  change ι.toRingHom (P.eval₂ (algebraMap (reesAlgebra I) (Polynomial R))
    (Polynomial.monomial 1 x)) = 0
  rw [Polynomial.hom_eval₂]
  have hact : ∀ (Q : Polynomial (reesAlgebra I)),
      (Polynomial.aeval φ Q ⟨1, h1_mem⟩ : Polynomial S) =
        Q.eval₂ (ι.toRingHom.comp (algebraMap (reesAlgebra I) (Polynomial R)))
          (ι (Polynomial.monomial 1 x)) := fun Q ↦
    Polynomial.induction_on' Q
      (fun _ _ hp hq ↦ by rw [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq,
        Polynomial.eval₂_add])
      (fun k c ↦ by
        rw [Polynomial.aeval_monomial, Polynomial.eval₂_monomial]
        have hpow : ∀ m : ℕ, ((φ ^ m) ⟨1, h1_mem⟩ : Polynomial S) =
            (ι (Polynomial.monomial 1 x)) ^ m := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', mul_apply_eq_comp]
            change ι (Polynomial.monomial 1 x) * ((φ ^ m) ⟨1, h1_mem⟩ : Polynomial S) = _
            rw [ih, pow_succ']
        change ((c • ((φ ^ k) ⟨1, h1_mem⟩) : M) : Polynomial S) = _
        rw [Submodule.coe_smul, hpow k, hsc]; rfl)
  have hP0 : (Polynomial.aeval φ P ⟨1, h1_mem⟩ : Polynomial S) = 0 := by
    change (P.eval₂ (algebraMap (reesAlgebra I) (Module.End (reesAlgebra I) M)) φ ⟨1, h1_mem⟩ :
      Polynomial S) = 0
    rw [hPφ]; rfl
  exact (hact P).symm.trans hP0

/-- If `R → S` is an integral extension with injective `algebraMap R S` and `S` is an integrally
closed principal ideal domain, then `I.integralClosureIdeal = (I.map (algebraMap R S)).comap
(algebraMap R S)` for every ideal `I : Ideal R`. -/
theorem integralClosureIdeal_eq_comap_map_of_isPrincipalIdealRing {R S : Type*} [CommRing R]
    [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) (I : Ideal R) :
    I.integralClosureIdeal = (I.map (algebraMap R S)).comap (algebraMap R S) := by
  refine le_antisymm ?_ (comap_map_le_integralClosureIdeal_of_isIntegral hinj I)
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (I.map (algebraMap R S))
  have hg_ic : (I.map (algebraMap R S)).IsIntegrallyClosedIdeal :=
    hg ▸ isIntegrallyClosedIdeal_span_singleton g
  rw [← Ideal.map_le_iff_le_comap]
  exact (map_integralClosureIdeal_le_integralClosureIdeal_map (algebraMap R S) I).trans_eq
    hg_ic.integralClosureIdeal_eq

end Ideal

namespace Algebra

/-- **Birational colength invariance**: if `R → S` is an algebra with injective `algebraMap R S`,
`x ∈ R` is `S`-regular (in particular, a nonzero element in an integral domain `S`), and both
`S ⧸ 1` and `R ⧸ (x)` have finite `R`-length, then
`Module.length R (R ⧸ Ideal.span {x}) = Module.length R (S ⧸ Ideal.span {algebraMap R S x})`. -/
theorem length_quotient_span_singleton_eq_of_length_quotient_ne_top {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (hinj : Function.Injective (algebraMap R S)) {x : R}
    (hx_reg : IsSMulRegular S x) (hSR : Module.length R (S ⧸ (1 : Submodule R S)) ≠ ⊤)
    (hRx : Module.length R (R ⧸ Ideal.span {x}) ≠ ⊤) :
    Module.length R (R ⧸ Ideal.span {x}) =
      Module.length R (S ⧸ Ideal.span {algebraMap R S x}) := by
  let e1 : R ≃ₗ[R] (1 : Submodule R S) := (LinearEquiv.ofInjective (Algebra.linearMap R S) hinj)
    |>.trans (LinearEquiv.ofEq _ _ Submodule.one_eq_range.symm)
  have hmap_x : Submodule.map e1.toLinearMap (Ideal.span {x}) =
      Submodule.comap (1 : Submodule R S).subtype (x • (1 : Submodule R S)) := by
    ext ⟨s, hs⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
      LinearEquiv.coe_coe, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_one]
    refine ⟨fun ⟨r, hr, hrs⟩ ↦ ?_, fun ⟨t, ⟨a, ha⟩, hxt⟩ ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨algebraMap R S a, ⟨a, rfl⟩,
        by rw [Algebra.smul_def, ← map_mul]; exact congrArg Subtype.val hrs⟩
    · exact ⟨x * a, Ideal.mem_span_singleton.mpr ⟨a, rfl⟩, Subtype.ext <| by
        change algebraMap R S (x * a) = s; rw [map_mul, ha, ← Algebra.smul_def]; exact hxt⟩
  have hlen_R := (Submodule.Quotient.equiv _ _ e1 hmap_x).length_eq
  have hSx_eq : (x • (⊤ : Submodule R S)) =
      (Ideal.span {algebraMap R S x}).restrictScalars R := Submodule.ext fun s ↦ by
    rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨t, _, hxt⟩ ↦ ⟨t, by rw [← hxt, Algebra.smul_def]⟩,
      fun ⟨t, ht⟩ ↦ ⟨t, Submodule.mem_top, by rw [Algebra.smul_def, ht]⟩⟩
  have h1 := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
    (Submodule.smul_le_self_of_tower x (1 : Submodule R S))
  have hSx_fin := ne_top_of_le_ne_top
    (by rw [h1, ← hlen_R]; exact WithTop.add_ne_top.mpr ⟨hRx, hSR⟩)
    (TauCeti.length_quotient_anti (smul_mono_right x le_top))
  rw [hlen_R, Module.length_quotient_smul_of_isSMulRegular (1 : Submodule R S) hx_reg hSR hSx_fin]
  exact (Submodule.quotEquivOfEq _ _ hSx_eq).length_eq

end Algebra

namespace IsLocalRing.IsAnalyticallyReduced

section AnalyticallyReducedDomain

variable {R : Type*} [CommRing R]

private lemma algebraMap_integralClosure_injective :
    Function.Injective (algebraMap R ↥(integralClosure R (FractionRing R))) :=
  Function.Injective.of_comp (f := Subtype.val) (IsFractionRing.injective R (FractionRing R))

private lemma smul_top_integralClosure_eq_restrictScalars (I : Ideal R) :
    I • (⊤ : Submodule R ↥(integralClosure R (FractionRing R))) =
      (I.map (algebraMap R ↥(integralClosure R (FractionRing R)))).restrictScalars R := by
  let Rbar := integralClosure R (FractionRing R)
  refine le_antisymm (Submodule.smul_le.mpr fun r hr y _ ↦ by
    rw [Submodule.restrictScalars_mem, Algebra.smul_def]
    exact Ideal.mul_mem_right y _ (Ideal.mem_map_of_mem _ hr)) fun y hy ↦ ?_
  rw [Submodule.restrictScalars_mem] at hy
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ hu hv ↦ add_mem hu hv)
    (fun c u _ hu ↦ Submodule.smul_induction_on hu
      (fun r hr z _ ↦ by
        rw [show c • (r • z) = r • (c * z) by
          rw [smul_eq_mul, Algebra.smul_def, Algebra.smul_def, mul_left_comm]]
        exact Submodule.smul_mem_smul hr Submodule.mem_top)
      (fun _ _ h₁ h₂ ↦ by rw [smul_eq_mul, mul_add]; exact add_mem h₁ h₂)) hy
  rintro _ ⟨r, hr, rfl⟩
  rw [show algebraMap R ↥Rbar r = r • (1 : ↥Rbar) by rw [Algebra.smul_def, mul_one]]
  exact Submodule.smul_mem_smul hr Submodule.mem_top

variable [IsDomain R] [IsLocalRing R]

private lemma ne_bot_of_isMaximalPrimary (hdim : ringKrullDim R = 1) {I : Ideal R}
    (hI : IsMaximalPrimary I) : I ≠ ⊥ := fun hbot ↦ by
  have hrad := isMaximalPrimary_iff.mp hI
  rw [hbot, (Ideal.isPrime_bot (α := R)).radical] at hrad
  let _ : Field R := (isField_iff_maximalIdeal_eq.mpr hrad.symm).toField
  exact zero_ne_one ((ringKrullDim_eq_zero_of_isField (Field.toIsField R)).symm.trans hdim)

variable [IsNoetherianRing R]

/-- Over a one-dimensional analytically reduced Noetherian local domain `R`, the integral closure
of any ideal `I` equals its contraction from the normalization
`Rbar = integralClosure R (FractionRing R)`. -/
theorem integralClosureIdeal_eq_comap_map (hred : IsAnalyticallyReduced R)
    (hdim : ringKrullDim R = 1) (I : Ideal R) :
    I.integralClosureIdeal =
      (I.map (algebraMap R ↥(integralClosure R (FractionRing R)))).comap
        (algebraMap R ↥(integralClosure R (FractionRing R))) := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  have : IsPrincipalIdealRing ↥(integralClosure R (FractionRing R)) :=
    hred.isPrincipalIdealRing_integralClosure
  exact Ideal.integralClosureIdeal_eq_comap_map_of_isPrincipalIdealRing
    algebraMap_integralClosure_injective I

/-- Over a one-dimensional analytically reduced Noetherian local domain `R`, for any nonzero
element `x ∈ R`, the colength of `(x)` in `R` equals the `R`-length of `Rbar ⧸ (x Rbar)`. -/
theorem length_quotient_span_singleton_eq_integralClosure (hred : IsAnalyticallyReduced R)
    (hdim : ringKrullDim R = 1) {x : R} (hx0 : x ≠ 0) :
    Module.length R (R ⧸ Ideal.span {x}) =
      Module.length R
        (↥(integralClosure R (FractionRing R)) ⧸
          Ideal.span {algebraMap R ↥(integralClosure R (FractionRing R)) x}) := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  let Rbar := integralClosure R (FractionRing R)
  have : Module.Finite R ↥Rbar := hred.finite_integralClosure
  have hx_reg : IsSMulRegular ↥Rbar x := fun _ _ hab ↦
    mul_left_cancel₀ (fun h0 ↦ hx0 (algebraMap_integralClosure_injective
      (h0.trans (map_zero _).symm))) (by simpa only [Algebra.smul_def] using hab)
  have hSR : Module.length R (↥Rbar ⧸ (1 : Submodule R ↥Rbar)) ≠ ⊤ := by
    obtain ⟨c, hc_mem, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (TauCeti.Algebra.conductor_integralClosure_ne_bot R)
    exact Module.length_ne_top_iff.mpr <| TauCeti.isFiniteLength_of_nonZeroDivisor_mem_annihilator
      (by rwa [← TauCeti.Algebra.conductor_eq_annihilator]) (mem_nonZeroDivisors_of_ne_zero hc0)
  have hRx : Module.length R (R ⧸ Ideal.span {x}) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr <| TauCeti.isFiniteLength_quotient_of_nonZeroDivisor_mem
      (Ideal.span {x}) (Ideal.mem_span_singleton_self x) (mem_nonZeroDivisors_of_ne_zero hx0)
  exact Algebra.length_quotient_span_singleton_eq_of_length_quotient_ne_top
    algebraMap_integralClosure_injective hx_reg hSR hRx

omit [IsDomain R] in
private lemma exists_principal_generator_map_integralClosure (hred : IsAnalyticallyReduced R)
    (hdim : ringKrullDim R = 1) {I : Ideal R} (hI0 : I ≠ ⊥) :
    ∃ g : ↥(integralClosure R (FractionRing R)), g ≠ 0 ∧
      I.map (algebraMap R ↥(integralClosure R (FractionRing R))) = Ideal.span {g} := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  have : IsPrincipalIdealRing ↥(integralClosure R (FractionRing R)) :=
    hred.isPrincipalIdealRing_integralClosure
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal
    (I.map (algebraMap R ↥(integralClosure R (FractionRing R))))
  refine ⟨g, fun hg0 ↦ ?_, hg⟩
  rw [hg0, Submodule.span_zero_singleton] at hg
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  exact ha0 (algebraMap_integralClosure_injective
    ((Ideal.mem_bot.mp (hg ▸ Ideal.mem_map_of_mem _ haI)).trans (map_zero _).symm))

/-- Over a one-dimensional analytically reduced Noetherian local domain `R`, if `Ideal.span {x}` is
a reduction of a nonzero ideal `I` on `R`, then `I Rbar = x Rbar` in the normalization
`Rbar = integralClosure R (FractionRing R)`. -/
theorem map_eq_map_span_singleton_of_isReductionOn (hred : IsAnalyticallyReduced R)
    (hdim : ringKrullDim R = 1) {I : Ideal R} (hI0 : I ≠ ⊥) {x : R}
    (hredI : (Ideal.span {x}).IsReductionOn I R) :
    I.map (algebraMap R ↥(integralClosure R (FractionRing R))) =
      (Ideal.span {x}).map (algebraMap R ↥(integralClosure R (FractionRing R))) := by
  let Rbar := integralClosure R (FractionRing R)
  obtain ⟨hxI, n, hn⟩ := (Ideal.isReductionOn_ring_iff (Ideal.span {x}) I).mp hredI
  refine le_antisymm ?_ (Ideal.map_mono hxI)
  have hmap_pow : (I.map (algebraMap R ↥Rbar)) ^ (n + 1) =
      Ideal.span {algebraMap R ↥Rbar x} * (I.map (algebraMap R ↥Rbar)) ^ n := by
    rw [← Ideal.map_pow, ← Ideal.map_pow, ← hn, Ideal.map_mul, Ideal.map_span, Set.image_singleton]
  obtain ⟨g, hg_ne, hg⟩ := exists_principal_generator_map_integralClosure hred hdim hI0
  rw [Ideal.map_span, Set.image_singleton]; rw [hg] at hmap_pow ⊢
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton] at hmap_pow
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp
    (hmap_pow ▸ Ideal.mem_span_singleton_self (g ^ (n + 1)))
  have hgt : g = algebraMap R ↥Rbar x * t := mul_right_cancel₀ (pow_ne_zero n hg_ne)
    (by rw [← pow_succ', ht]; ring)
  exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨t, hgt⟩)

/-- Over a one-dimensional analytically reduced Noetherian local domain `R` with infinite residue
field, the Hilbert–Samuel multiplicity of any `𝔪`-primary ideal `I` equals the `R`-length of
`Rbar ⧸ I Rbar`. -/
theorem hilbertCoeff_adicFiltration_one_zero_eq_length_integralClosure [Infinite (ResidueField R)]
    (hred : IsAnalyticallyReduced R) (hdim : ringKrullDim R = 1) {I : Ideal R}
    (hI : IsMaximalPrimary I) :
    (I.adicFiltration R).hilbertCoeff 1 0 =
      ((Module.length R (↥(integralClosure R (FractionRing R)) ⧸
        I.map (algebraMap R ↥(integralClosure R (FractionRing R))))).toNat : ℤ) := by
  obtain ⟨x, _, hmin⟩ := exists_span_singleton_isMinimalReduction hdim hI
  have hx_prim := isMaximalPrimary_of_isReductionOn hI hmin.isReductionOn
  have hx0 : x ≠ 0 := fun h0 ↦
    ne_bot_of_isMaximalPrimary hdim hx_prim (by rw [h0, Ideal.span_singleton_eq_bot])
  have hRx_fin : Module.length R (R ⧸ (x • (⊤ : Submodule R R))) ≠ ⊤ := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
    exact length_quotient_ne_top_of_isMaximalPrimary hx_prim
  have hfin_R : ∀ n : ℕ, Module.length R (R ⧸ (I ^ n • (⊤ : Submodule R R))) ≠ ⊤ := fun n ↦ by
    rw [smul_eq_mul, Ideal.mul_top]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [pow_zero, Ideal.one_eq_top]
      have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
      simp
    · exact length_quotient_ne_top_of_isMaximalPrimary (hI.pow hn)
  rw [hmin.isReductionOn.hilbertCoeff_adicFiltration_one_zero
    (fun _ _ hab ↦ mul_left_cancel₀ hx0 (by simpa only [smul_eq_mul] using hab)) hRx_fin hfin_R]
  have hmap := hred.map_eq_map_span_singleton_of_isReductionOn hdim
    (ne_bot_of_isMaximalPrimary hdim hI) hmin.isReductionOn
  rw [Ideal.map_span, Set.image_singleton] at hmap
  have hlen := hred.length_quotient_span_singleton_eq_integralClosure hdim hx0
  rw [← hmap] at hlen
  rw [(Submodule.quotEquivOfEq _ _ (by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top] :
      (x • (⊤ : Submodule R R)) = Ideal.span {x})).length_eq, hlen]

/-- **Rees's multiplicity theorem in dimension `1`**: over a one-dimensional analytically reduced
Noetherian local domain `R` with infinite residue field, for `𝔪`-primary ideals `I ≤ J`,
`I.integralClosureIdeal = J.integralClosureIdeal` if and only if `e_0(I; R) = e_0(J; R)`. -/
theorem rees_multiplicity_iff [Infinite (ResidueField R)] (hred : IsAnalyticallyReduced R)
    (hdim : ringKrullDim R = 1) {I J : Ideal R} (hI : IsMaximalPrimary I)
    (hJ : IsMaximalPrimary J) (hIJ : I ≤ J) :
    I.integralClosureIdeal = J.integralClosureIdeal ↔
      (I.adicFiltration R).hilbertCoeff 1 0 = (J.adicFiltration R).hilbertCoeff 1 0 := by
  let Rbar := integralClosure R (FractionRing R)
  have hI0 : I ≠ ⊥ := ne_bot_of_isMaximalPrimary hdim hI
  have hJ0 : J ≠ ⊥ := ne_bot_of_isMaximalPrimary hdim hJ
  have hmap_le : I.map (algebraMap R ↥Rbar) ≤ J.map (algebraMap R ↥Rbar) := Ideal.map_mono hIJ
  have hI_mult := hred.hilbertCoeff_adicFiltration_one_zero_eq_length_integralClosure hdim hI
  have hJ_mult := hred.hilbertCoeff_adicFiltration_one_zero_eq_length_integralClosure hdim hJ
  refine ⟨fun hic ↦ ?_, fun he0 ↦ ?_⟩
  · have hred_IJ :=
      (Ideal.isReduction_iff_integralClosureIdeal_eq hIJ (IsNoetherian.noetherian J)).mpr hic
    obtain ⟨x, _, hmin⟩ := exists_span_singleton_isMinimalReduction hdim hI
    have hred_xI : (Ideal.span {x}).IsReduction I :=
      (Ideal.isReduction_iff _ _).mpr ((Ideal.isReductionOn_ring_iff _ _).mp hmin.isReductionOn)
    have hred_xJ : (Ideal.span {x}).IsReductionOn J R :=
      (Ideal.isReductionOn_ring_iff _ _).mpr
        ((Ideal.isReduction_iff _ _).mp (hred_xI.trans hred_IJ))
    have hmap_eq : I.map (algebraMap R ↥Rbar) = J.map (algebraMap R ↥Rbar) :=
      (hred.map_eq_map_span_singleton_of_isReductionOn hdim hI0 hmin.isReductionOn).trans
        (hred.map_eq_map_span_singleton_of_isReductionOn hdim hJ0 hred_xJ).symm
    have hq_eq : Module.length R (↥Rbar ⧸ I.map (algebraMap R ↥Rbar)) =
        Module.length R (↥Rbar ⧸ J.map (algebraMap R ↥Rbar)) :=
      (Submodule.quotEquivOfEq _ _ (congrArg (Submodule.restrictScalars R) hmap_eq)).length_eq
    exact hI_mult.trans ((congrArg (fun n : ℕ∞ ↦ (n.toNat : ℤ)) hq_eq).trans hJ_mult.symm)
  · have hfin_I : Module.length R (↥Rbar ⧸ I.map (algebraMap R ↥Rbar)) ≠ ⊤ := by
      obtain ⟨x, _, hmin⟩ := exists_span_singleton_isMinimalReduction hdim hI
      have hx_prim := isMaximalPrimary_of_isReductionOn hI hmin.isReductionOn
      have hx0 : x ≠ 0 := fun h0 ↦
        ne_bot_of_isMaximalPrimary hdim hx_prim (by rw [h0, Ideal.span_singleton_eq_bot])
      have hmap := hred.map_eq_map_span_singleton_of_isReductionOn hdim hI0 hmin.isReductionOn
      rw [Ideal.map_span, Set.image_singleton] at hmap
      exact ((Submodule.quotEquivOfEq _ _ (congrArg (Submodule.restrictScalars R) hmap)).length_eq
        |>.trans (hred.length_quotient_span_singleton_eq_integralClosure hdim hx0).symm).trans_ne
        (length_quotient_ne_top_of_isMaximalPrimary hx_prim)
    let IR : Submodule R ↥Rbar := (I.map (algebraMap R ↥Rbar)).restrictScalars R
    let JR : Submodule R ↥Rbar := (J.map (algebraMap R ↥Rbar)).restrictScalars R
    have hIR_le_JR : IR ≤ JR := fun _ hy ↦ hmap_le hy
    have hfin_IR : Module.length R (↥Rbar ⧸ IR) ≠ ⊤ := hfin_I
    have hfin_JR : Module.length R (↥Rbar ⧸ JR) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_IR (TauCeti.length_quotient_anti hIR_le_JR)
    have htoNat : (Module.length R (↥Rbar ⧸ IR)).toNat = (Module.length R (↥Rbar ⧸ JR)).toNat :=
      Int.ofNat.inj <| by
        change ((Module.length R (↥Rbar ⧸ I.map (algebraMap R ↥Rbar))).toNat : ℤ) =
          ((Module.length R (↥Rbar ⧸ J.map (algebraMap R ↥Rbar))).toNat : ℤ)
        exact hI_mult.symm.trans (he0.trans hJ_mult)
    have hlen_eq : Module.length R (↥Rbar ⧸ IR) = Module.length R (↥Rbar ⧸ JR) := by
      rw [← ENat.natCast_toNat hfin_IR, ← ENat.natCast_toNat hfin_JR, htoNat]
    have hsub_eq := Module.eq_of_le_of_length_quotient_eq hIR_le_JR hfin_IR hlen_eq.symm
    have hmap_eq := Ideal.ext fun y ↦ (SetLike.ext_iff.mp hsub_eq y).symm
    exact (hred.integralClosureIdeal_eq_comap_map hdim I).trans
      ((congrArg (Ideal.comap (algebraMap R ↥Rbar)) hmap_eq).trans
        (hred.integralClosureIdeal_eq_comap_map hdim J).symm)

/-- **Unconditional PID-scaling isomorphism for the normalization**: over any one-dimensional
analytically reduced Noetherian local domain `R` (without assuming an infinite residue field), for
every nonzero ideal `I : Ideal R`, `I • (⊤ : Submodule R Rbar) ≃ₗ[R] Rbar`. -/
theorem nonempty_linearEquiv_mul_integralClosure (hred : IsAnalyticallyReduced R)
    (hdim : ringKrullDim R = 1) {I : Ideal R} (hI0 : I ≠ ⊥) :
    Nonempty (↥(I • (⊤ : Submodule R ↥(integralClosure R (FractionRing R)))) ≃ₗ[R]
      ↥(integralClosure R (FractionRing R))) := by
  let Rbar := integralClosure R (FractionRing R)
  obtain ⟨g, hg_ne, hg⟩ := exists_principal_generator_map_integralClosure hred hdim hI0
  let φ : ↥Rbar →ₗ[R] ↥Rbar :=
    { toFun := fun y ↦ g * y, map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun r y ↦ by
        change g * (r • y) = r • (g * y); rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm] }
  have hrange : LinearMap.range φ = I • (⊤ : Submodule R ↥Rbar) := by
    rw [smul_top_integralClosure_eq_restrictScalars I, hg]; ext y
    change (∃ x, g * x = y) ↔ y ∈ Ideal.span {g}
    rw [Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]; exact exists_congr fun _ ↦ eq_comm
  exact ⟨((LinearEquiv.ofInjective φ fun _ _ h ↦ mul_left_cancel₀ hg_ne h).trans
    (LinearEquiv.ofEq _ _ hrange)).symm⟩

omit [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] in
private lemma conductor_mul_eq_spanSingleton_mul_conductor {I : Ideal R}
    {g : ↥(integralClosure R (FractionRing R))}
    (hg : I.map (algebraMap R ↥(integralClosure R (FractionRing R))) = Ideal.span {g}) (x : R) :
    x ∈ I * TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)) ↔
      ∃ y ∈ TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)),
        algebraMap R (FractionRing R) x =
          (g : FractionRing R) * algebraMap R (FractionRing R) y := by
  let K := FractionRing R; let Rbar := integralClosure R K
  let c := TauCeti.Algebra.conductor R ↥Rbar
  have hmul_c (z : ↥Rbar) (y : R) (hy : y ∈ c) :
      ∃ w ∈ c, algebraMap R K w = (z : K) * algebraMap R K y := by
    obtain ⟨w, hw⟩ := (TauCeti.Algebra.mem_conductor_iff.mp hy) z
    have hw' : algebraMap R ↥Rbar w = z * algebraMap R ↥Rbar y := hw.trans (mul_comm _ _)
    refine ⟨w, TauCeti.Algebra.mem_conductor_iff.mpr fun b ↦ ?_,
      by simpa only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using congrArg Subtype.val hw'⟩
    obtain ⟨v, hv⟩ := (TauCeti.Algebra.mem_conductor_iff.mp hy) (z * b)
    exact ⟨v, hv.trans (by rw [hw']; ring)⟩
  refine ⟨fun hx ↦ ?_, fun ⟨y, hyc, hxy⟩ ↦ ?_⟩
  · refine Submodule.mul_induction_on hx (fun a haI y hyc ↦ ?_)
      (fun _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦
        ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [map_add, map_add, h₁, h₂, mul_add]⟩)
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (hg ▸ Ideal.mem_map_of_mem _ haI)
    obtain ⟨w, hwc, hwK⟩ := hmul_c t y hyc
    have htK : algebraMap R K a = (g : K) * (t : K) := by
      simpa only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using congrArg Subtype.val ht
    exact ⟨w, hwc, by rw [map_mul, htK, mul_assoc, ← hwK]⟩
  · have hgen : ∀ z ∈ I.map (algebraMap R ↥Rbar),
        ∃ u ∈ I * c, algebraMap R K u = (z : K) * algebraMap R K y := fun z hz ↦
      Submodule.span_induction
        (fun _ ⟨a, haI, hza⟩ ↦ ⟨a * y, Ideal.mul_mem_mul haI hyc, by
          subst hza; rw [map_mul, Subalgebra.coe_algebraMap]⟩) ⟨0, zero_mem _, by simp⟩
        (fun _ _ _ _ ⟨u₁, hu₁, h₁⟩ ⟨u₂, hu₂, h₂⟩ ↦
          ⟨u₁ + u₂, add_mem hu₁ hu₂, by rw [map_add, h₁, h₂, Subalgebra.coe_add, add_mul]⟩)
        (fun b w _ ⟨u, hu, hu_eq⟩ ↦ by
          obtain ⟨u', hu', hu'_eq⟩ :
              ∃ v' ∈ I * c, algebraMap R K v' = (b : K) * algebraMap R K u :=
            Submodule.mul_induction_on hu
              (fun a haI y' hy' ↦ by
                obtain ⟨w', hw'c, hw'K⟩ := hmul_c b y' hy'
                exact ⟨a * w', Ideal.mul_mem_mul haI hw'c, by rw [map_mul, map_mul, hw'K]; ring⟩)
              (fun _ _ ⟨v₁, hv₁, h₁⟩ ⟨v₂, hv₂, h₂⟩ ↦
                ⟨v₁ + v₂, add_mem hv₁ hv₂, by rw [map_add, map_add, h₁, h₂, mul_add]⟩)
          exact ⟨u', hu', by rw [hu'_eq, hu_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc]⟩) hz
    obtain ⟨u, hu, hu_eq⟩ := hgen g (hg.symm ▸ Ideal.mem_span_singleton_self g)
    rwa [IsFractionRing.injective R K (hxy.trans hu_eq.symm)]

/-- **Unconditional PID-scaling isomorphism for the conductor**: over any one-dimensional
analytically reduced Noetherian local domain `R` (without assuming an infinite residue field), for
every nonzero ideal `I : Ideal R`, `I • (⊤ : Submodule R 𝔠) ≃ₗ[R] 𝔠`, where
`𝔠 = TauCeti.Algebra.conductor R Rbar`. -/
theorem nonempty_linearEquiv_mul_conductor (hred : IsAnalyticallyReduced R)
    (hdim : ringKrullDim R = 1) {I : Ideal R} (hI0 : I ≠ ⊥) :
    Nonempty (↥(I • (⊤ : Submodule R ↥(TauCeti.Algebra.conductor R
        ↥(integralClosure R (FractionRing R))))) ≃ₗ[R]
      ↥(TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)))) := by
  let K := FractionRing R; let Rbar := integralClosure R K
  let c : Ideal R := TauCeti.Algebra.conductor R ↥Rbar
  obtain ⟨g, hg_ne, hg⟩ := exists_principal_generator_map_integralClosure hred hdim hI0
  have hg_K_ne : (g : K) ≠ 0 := fun h0 ↦ hg_ne (Subtype.ext h0)
  have hchar := conductor_mul_eq_spanSingleton_mul_conductor hg
  have hmul_c : ∀ x : ↥c, ∃ y ∈ I * c, algebraMap R K y = (g : K) * algebraMap R K x.1 := fun x ↦ by
    obtain ⟨y, hy⟩ := (TauCeti.Algebra.mem_conductor_iff.mp x.2) g
    have hyK : algebraMap R K y = (g : K) * algebraMap R K x.1 := by
      simpa only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, mul_comm] using
        congrArg Subtype.val hy
    exact ⟨y, (hchar y).mpr ⟨x.1, x.2, hyK⟩, hyK⟩
  have hIc_le : I * c ≤ c := Ideal.mul_le.mpr fun a _ _ hb ↦ c.mul_mem_left a hb
  have hIsmul : I • (⊤ : Submodule R ↥c) = Submodule.comap c.subtype (I * c) := by
    apply Submodule.map_injective_of_injective c.injective_subtype
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, smul_eq_mul,
      Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hIc_le)]
  choose f hf_mem hf_eq using hmul_c
  let φ : ↥c →ₗ[R] ↥(I • (⊤ : Submodule R ↥c)) :=
    { toFun := fun x ↦ ⟨⟨f x, hIc_le (hf_mem x)⟩,
        by rw [hIsmul, Submodule.mem_comap]; exact hf_mem x⟩
      map_add' := fun x y ↦ Subtype.ext <| Subtype.ext <| IsFractionRing.injective R K <| by
        change algebraMap R K (f (x + y)) = algebraMap R K (f x + f y)
        rw [hf_eq (x + y), map_add, hf_eq x, hf_eq y, Submodule.coe_add, map_add, mul_add]
      map_smul' := fun r x ↦ Subtype.ext <| Subtype.ext <| IsFractionRing.injective R K <| by
        change algebraMap R K (f (r • x)) = algebraMap R K (r * f x)
        rw [hf_eq (r • x), map_mul, hf_eq x, Submodule.coe_smul_of_tower, smul_eq_mul, map_mul,
          mul_left_comm] }
  refine ⟨(LinearEquiv.ofBijective φ ⟨fun x y hxy ↦ Subtype.ext <|
      IsFractionRing.injective R K <| mul_left_cancel₀ hg_K_ne <| by
        have hval : f x = f y := congrArg (fun z ↦ (z.1 : R)) hxy
        rw [← hf_eq x, ← hf_eq y, hval],
    fun ⟨⟨y, _⟩, hyI⟩ ↦ ?_⟩).symm⟩
  obtain ⟨x, hxc, hxy⟩ := (hchar y).mp (by rw [hIsmul, Submodule.mem_comap] at hyI; exact hyI)
  refine ⟨⟨x, hxc⟩, Subtype.ext <| Subtype.ext <| IsFractionRing.injective R K ?_⟩
  change algebraMap R K (f ⟨x, hxc⟩) = algebraMap R K y; rw [hf_eq ⟨x, hxc⟩, hxy]

omit [IsDomain R] in
private lemma isMaximalCohenMacaulay_of_isDomain_module_finite_submodule
    (hdim : ringKrullDim R = 1) {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Small R] (htf : ∀ r : R, r ≠ 0 → IsSMulRegular M r) : Module.IsMaximalCohenMacaulay R M := by
  have hm_ne : maximalIdeal R ≠ ⊥ := fun hbot ↦ by
    let _ : Field R := (isField_iff_maximalIdeal_eq.mpr hbot).toField
    exact zero_ne_one ((ringKrullDim_eq_zero_of_isField (Field.toIsField R)).symm.trans hdim)
  obtain ⟨r, hr_max, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_ne
  have h1 : 1 ≤ depth (ModuleCat.of R M) := Order.one_le_iff_ne_zero.mpr fun h0 ↦
    let hass := depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes.mp h0
    let hmem : r ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := Set.mem_biUnion hass hr_max
    (biUnion_associatedPrimes_eq_compl_regular R M ▸ hmem) (htf r hr0)
  exact ⟨inferInstance, by rw [hdim]; exact WithBot.coe_le_coe.mpr h1⟩

/-- Over a one-dimensional analytically reduced Noetherian local domain `R` with infinite residue
field, the normalization `Rbar = integralClosure R (FractionRing R)` is `I`-Ulrich for every
`𝔪`-primary ideal `I`. -/
theorem isIdealUlrich_integralClosure [Infinite (ResidueField R)] (hred : IsAnalyticallyReduced R)
    (hdim : ringKrullDim R = 1) {I : Ideal R} (hI : IsMaximalPrimary I) :
    Module.IsIdealUlrich R I ↥(integralClosure R (FractionRing R)) := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  let Rbar := integralClosure R (FractionRing R)
  have : Module.Finite R ↥Rbar := hred.finite_integralClosure
  have : Nontrivial ↥Rbar := algebraMap_integralClosure_injective.nontrivial
  have hMCM := isMaximalCohenMacaulay_of_isDomain_module_finite_submodule hdim fun r hr0 a b hab ↦
    mul_left_cancel₀ (fun h0 ↦ hr0 (algebraMap_integralClosure_injective
      (h0.trans (map_zero _).symm)))
      (by change r • a = r • b at hab; rwa [Algebra.smul_def, Algebra.smul_def] at hab)
  obtain ⟨x, _, hmin⟩ := exists_span_singleton_isMinimalReduction hdim hI
  rw [Module.isIdealUlrich_iff_smul_eq_span_singleton hdim hI hmin.isReductionOn hMCM]
  have hmap := hred.map_eq_map_span_singleton_of_isReductionOn hdim
    (ne_bot_of_isMaximalPrimary hdim hI) hmin.isReductionOn
  have hx_eq : x • (⊤ : Submodule R ↥Rbar) =
      ((Ideal.span {x}).map (algebraMap R ↥Rbar)).restrictScalars R := by
    rw [Ideal.map_span, Set.image_singleton]
    ext y; rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨z, _, hxz⟩ ↦ ⟨z, by rw [← hxz, Algebra.smul_def]⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, Submodule.mem_top, by rw [Algebra.smul_def, hz]⟩⟩
  rw [smul_top_integralClosure_eq_restrictScalars I, hx_eq, hmap]

/-- Over a one-dimensional analytically reduced Noetherian local domain `R` with infinite residue
field, the conductor `𝔠 = TauCeti.Algebra.conductor R Rbar` is `I`-Ulrich for every `𝔪`-primary
ideal `I`. -/
theorem isIdealUlrich_conductor [Infinite (ResidueField R)] (hred : IsAnalyticallyReduced R)
    (hdim : ringKrullDim R = 1) {I : Ideal R} (hI : IsMaximalPrimary I) :
    Module.IsIdealUlrich R I ↥(TauCeti.Algebra.conductor R
      ↥(integralClosure R (FractionRing R))) := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  let Rbar := integralClosure R (FractionRing R)
  have : Module.Finite R ↥Rbar := hred.finite_integralClosure
  let c : Ideal R := TauCeti.Algebra.conductor R ↥Rbar
  have : Nontrivial ↥c := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (TauCeti.Algebra.conductor_integralClosure_ne_bot R)
    exact ⟨⟨⟨a, ha⟩, 0, fun h ↦ ha0 (congrArg Subtype.val h)⟩⟩
  have : Module.Finite R ↥c := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian c)
  have hMCM := isMaximalCohenMacaulay_of_isDomain_module_finite_submodule hdim fun r hr0 a b hab ↦
    Subtype.ext <| mul_left_cancel₀ hr0 <| by
      change (r • a : ↥c).1 = (r • b : ↥c).1 at *
      simpa only [Submodule.coe_smul_of_tower, smul_eq_mul] using congrArg Subtype.val hab
  obtain ⟨x, _, hmin⟩ := exists_span_singleton_isMinimalReduction hdim hI
  rw [Module.isIdealUlrich_iff_smul_eq_span_singleton hdim hI hmin.isReductionOn hMCM]
  have hmap := hred.map_eq_map_span_singleton_of_isReductionOn hdim
    (ne_bot_of_isMaximalPrimary hdim hI) hmin.isReductionOn
  rw [Ideal.map_span, Set.image_singleton] at hmap
  apply Submodule.map_injective_of_injective c.injective_subtype
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype,
    Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_subtype,
    ← Submodule.ideal_span_singleton_smul, smul_eq_mul, smul_eq_mul]
  ext z; rw [conductor_mul_eq_spanSingleton_mul_conductor hmap z]
  refine ⟨fun ⟨y, hyc, hzy⟩ ↦ ?_, fun hz ↦ Submodule.mul_induction_on hz
    (fun a ha y hyc ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨r * y, c.mul_mem_left r hyc, by simp [mul_assoc]⟩)
    (fun _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦
      ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [map_add, map_add, h₁, h₂, mul_add]⟩)⟩
  have heq : z = x * y := IsFractionRing.injective R (FractionRing R)
    (by simpa only [Subalgebra.coe_algebraMap, map_mul] using hzy)
  rw [heq]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hyc

end AnalyticallyReducedDomain

end IsLocalRing.IsAnalyticallyReduced

end NormalizationReesAndConductor

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

namespace Module

private lemma maximalIdeal_zmod_four_eq_span_two :
    IsLocalRing.maximalIdeal (ZMod 4) = Ideal.span {(2 : ZMod 4)} := by
  refine le_antisymm (fun x hx ↦ ?_) (IsLocalRing.le_maximalIdeal fun htop ↦ by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ZMod 4) ∈ _)
    revert c; decide)
  have h2 : ∀ z : ZMod 4, ¬ IsUnit z → z = 0 ∨ z = 2 := by decide
  rcases h2 x ((IsLocalRing.mem_maximalIdeal x).mp hx) with rfl | rfl
  · exact zero_mem _
  · exact Ideal.mem_span_singleton_self 2

/-- Positive `[Nontrivial]` Ulrich witness in dimension `1`: `PowerSeries ℚ` is an Ulrich module
over itself (`dim = 1`, `μ = 1 = e_0`). -/
theorem isUlrich_powerSeries_rat : IsUlrich (PowerSeries ℚ) (PowerSeries ℚ) := by
  have hdim := IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries ℚ)
  have : TauCeti.Ring.IsCohenMacaulay (PowerSeries ℚ) :=
    TauCeti.Ring.isCohenMacaulay_of_isReduced_of_ringKrullDim_eq_one hdim
  rw [isUlrich_iff_of_ringKrullDim_eq_one hdim,
    IsLocalRing.hilbertCoeff_maximalIdeal_powerSeries_rat]
  refine ⟨inferInstance, TauCeti.Ring.IsCohenMacaulay.isMaximalCohenMacaulay_self _, ?_⟩
  have hsp := length_quotient_maximalIdeal_smul_top_eq_spanFinrank
    (R := PowerSeries ℚ) (M := PowerSeries ℚ)
  rw [smul_eq_mul, Ideal.mul_top, Ideal.length_quotient_eq_one] at hsp
  have h1 : (⊤ : Submodule (PowerSeries ℚ) (PowerSeries ℚ)).spanFinrank = 1 :=
    ENat.natCast_inj.mp (by simpa using hsp.symm)
  rw [h1]; rfl

/-- Positive `[Nontrivial]` Artinian Ulrich witness: over `ZMod 4`, the residue field
`ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}` is Ulrich (`dim = 0`, `μ = 1 = ℓ`). -/
theorem isUlrich_zmod_four_quotient_span_two :
    IsUlrich (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) := by
  let Q := ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}
  have hdim : ringKrullDim (ZMod 4) = (0 : ℕ) := by
    simpa using ringKrullDimZero_iff_ringKrullDim_eq_zero.mp
      (inferInstance : Ring.KrullDimLE 0 (ZMod 4))
  have hQ_nt : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ZMod 4) ∈ _)
    revert c; decide
  have hlenQ : Module.length (ZMod 4) Q = 1 := by
    change Module.length (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) = 1
    rw [← maximalIdeal_zmod_four_eq_span_two, Ideal.length_quotient_eq_one]
  have hsmul0 : IsLocalRing.maximalIdeal (ZMod 4) • (⊤ : Submodule (ZMod 4) Q) = ⊥ :=
    eq_bot_iff.mpr <| Submodule.smul_le.mpr fun r hr q _ ↦ by
      rw [Submodule.mem_bot]; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (maximalIdeal_zmod_four_eq_span_two ▸ hr)
      exact (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {(2 : ZMod 4)})).mpr
        (Ideal.mem_span_singleton.mpr ⟨b * a, by ring⟩)
  have h := length_quotient_maximalIdeal_smul_top_eq_spanFinrank (R := ZMod 4) (M := Q)
  rw [hsmul0, (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq, hlenQ] at h
  have hspan : (⊤ : Submodule (ZMod 4) Q).spanFinrank = 1 :=
    ENat.natCast_inj.mp (by simpa using h.symm)
  have he0 : ((IsLocalRing.maximalIdeal (ZMod 4)).adicFiltration Q).hilbertCoeff 0 0 = 1 := by
    rw [Ideal.Filtration.hilbertCoeff_zero_zero_of_eventually_eq_bot (by simp [hlenQ]) (N₀ := 0)
      (fun n _ ↦ by rw [Ideal.adicFiltration_N, pow_succ, mul_smul, hsmul0, Submodule.smul_bot]),
      hlenQ]; rfl
  exact ⟨hQ_nt, IsLocalRing.isMaximalCohenMacaulay_zmod4_quot_span_two, 0, hdim,
    by rw [hspan, he0]; rfl⟩

/-- Negative `[Nontrivial]` Artinian witness: `ZMod 4` is not Ulrich over itself (`dim = 0`,
`μ(ZMod 4) = 1 ≠ 2 = e_0(𝔪; ZMod 4)`). -/
theorem not_isUlrich_zmod_four : ¬ IsUlrich (ZMod 4) (ZMod 4) := by
  rintro ⟨_, _, d, hd, hspan⟩
  have hdim0 : ringKrullDim (ZMod 4) = (0 : ℕ) := by
    simpa using ringKrullDimZero_iff_ringKrullDim_eq_zero.mp
      (inferInstance : Ring.KrullDimLE 0 (ZMod 4))
  obtain rfl : d = 0 := ENat.natCast_inj.mp (WithBot.coe_inj.mp (hd.symm.trans hdim0))
  have h := length_quotient_maximalIdeal_smul_top_eq_spanFinrank (R := ZMod 4) (M := ZMod 4)
  rw [smul_eq_mul, Ideal.mul_top, Ideal.length_quotient_eq_one] at h
  have hspan1 : (⊤ : Submodule (ZMod 4) (ZMod 4)).spanFinrank = 1 :=
    ENat.natCast_inj.mp (by simpa using h.symm)
  rw [maximalIdeal_zmod_four_eq_span_two,
    Ideal.Filtration.hilbertCoeff_adicFiltration_span_two_zmod_four, hspan1] at hspan
  omega

end Module

end Witnesses
