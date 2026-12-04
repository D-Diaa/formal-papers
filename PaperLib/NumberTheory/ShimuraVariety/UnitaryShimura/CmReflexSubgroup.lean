/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.NumberField.CMField
public import PaperLib.NumberTheory.UnitaryShimura.ZeroLocusLattice
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.NumberTheory.RamificationInertia.Unramified

import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inflated CM Galois Subgroups, Reflex Partners, and Frobenius–Inertia Cosets

Under standard Lean axioms, this module develops the Galois theory of complex-multiplication
subgroups, reflex-partner coset duality, finite-place unramified abelian CM extensions, Stirling
factorial upper bounds, finite-modulus quadratic real-zero-free intervals, Artin Frobenius–inertia
cosets, squarefree radicals, and descended CM half-degrees.

## Main definitions

* `CmReflexSubgroup.cmConjAut`,
  `cmInflatedSubgroup`, `cmReflexPartner`, `IsCMUnramifiedExtension`.
* `CmReflexSubgroup.isPrimePowFrobeniusCoset`,
  `primeInertiaOrder`, `natRadical`, `descendedCmDegree`, `IsArtinFrobeniusLift`.
* `CmReflexSubgroup.quadNeg3ToCyclotomicTwelve`.

## Main results

* `cmConjAut_notMem_cmInflatedSubgroup`, `cmReflexPartner_mem_cmInflatedSubgroup_iff`.
* `isCMUnramifiedExtension_of_coprime_conj_diff`, `isCMUnramifiedExtension_cyclotomicTwelve`,
  `not_isCMUnramifiedExtension_cyclotomicFour`.
* `log_natFactorial_floor_le_stirling`, `exists_quad_real_zero_free_interval_le`,
  `one_le_primeInertiaOrder`, `one_le_natRadical`, `one_le_descendedCmDegree`.

## References

* G. Shimura, *Abelian Varieties with Complex Multiplication and Modular Functions*, Princeton
  University Press, 1998.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer GTM **83**, 1997.
-/

public section

open Complex Finset IsDedekindDomain NumberField Submodule UnitaryShimura
open scoped BigOperators NumberField Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup

/-! ### 1. Inflated CM Subgroups, Reflex Partners, Unramified CM Extensions, and Stirling Bounds -/

section InflatedCMAndStirling

/-- Canonical $\mathbb{Q}$-automorphism of a CM number field `E` given by restricting scalars on
`NumberField.IsCMField.complexConj E` to `ℚ`. -/
@[expose] noncomputable def cmConjAut (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    E ≃ₐ[ℚ] E :=
  (NumberField.IsCMField.complexConj E).restrictScalars ℚ

/-- Evaluation of `cmConjAut` agrees with `NumberField.IsCMField.complexConj`. -/
@[scoped simp]
theorem cmConjAut_apply {E : Type*} [Field E] [NumberField E] [IsCMField E] (x : E) :
    cmConjAut E x = NumberField.IsCMField.complexConj E x :=
  rfl

/-- Fixing subgroup $\mathrm{Gal}(E / \iota_K(K)) \le \mathrm{Gal}(E / \mathbb{Q})$ attached to an
embedded subfield `ιK : K →ₐ[ℚ] E`, parametrizing the inflated CM type of `(E, K)`. -/
@[expose] def cmInflatedSubgroup {K E : Type*} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
    (ιK : K →ₐ[ℚ] E) : Subgroup (E ≃ₐ[ℚ] E) where
  carrier := {σ : E ≃ₐ[ℚ] E | ∀ x : K, σ (ιK x) = ιK x}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ x := by
    change σ (τ (ιK x)) = ιK x
    rw [hτ x, hσ x]
  inv_mem' {σ} hσ x := σ.injective (by simp [hσ x])

/-- Underlying carrier equation for `cmInflatedSubgroup`. -/
theorem cmInflatedSubgroup_def {K E : Type*} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
    (ιK : K →ₐ[ℚ] E) :
    (cmInflatedSubgroup ιK : Set (E ≃ₐ[ℚ] E)) =
      {σ : E ≃ₐ[ℚ] E | ∀ x : K, σ (ιK x) = ιK x} :=
  rfl

/-- Membership characterization for `cmInflatedSubgroup`. -/
theorem mem_cmInflatedSubgroup_iff {K E : Type*} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
    {ιK : K →ₐ[ℚ] E} {σ : E ≃ₐ[ℚ] E} :
    σ ∈ cmInflatedSubgroup ιK ↔ ∀ x : K, σ (ιK x) = ιK x :=
  Iff.rfl

/-- Shimura reflex-conjugate partner $\tau \sigma^{-1} c \in \mathrm{Gal}(E / \mathbb{Q})$ of a
Galois automorphism `σ` relative to a CM-type translate `τ` and `cmConjAut E`. -/
@[expose] noncomputable def cmReflexPartner {K E : Type*} [Field K] [Field E] [NumberField E]
    [IsCMField E] [Algebra ℚ K] (_ιK : K →ₐ[ℚ] E) (τ σ : E ≃ₐ[ℚ] E) : E ≃ₐ[ℚ] E :=
  τ * σ⁻¹ * cmConjAut E

/-- Definitional expansion of `cmReflexPartner`. -/
@[scoped simp]
theorem cmReflexPartner_apply {K E : Type*} [Field K] [Field E] [NumberField E] [IsCMField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (τ σ : E ≃ₐ[ℚ] E) :
    cmReflexPartner ιK τ σ = τ * σ⁻¹ * cmConjAut E :=
  rfl

/-- Left-translation equivariance of `cmReflexPartner`. -/
theorem cmReflexPartner_mul_left {K E : Type*} [Field K] [Field E] [NumberField E] [IsCMField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (τ₁ τ₂ σ : E ≃ₐ[ℚ] E) :
    cmReflexPartner ιK (τ₁ * τ₂) σ = τ₁ * cmReflexPartner ιK τ₂ σ := by
  simp only [cmReflexPartner_apply, mul_assoc]

private theorem exists_complex_im_ne_zero_of_discr_lt_zero
    (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    (hdiscr : NumberField.discr K < 0) (φ : K →+* ℂ) :
    ∃ x : K, (φ x).im ≠ 0 := by
  by_contra hreal
  push Not at hreal
  have hrank : Module.finrank ℚ K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  have hnr : NumberField.InfinitePlace.nrComplexPlaces K = 1 :=
    NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero hdiscr (by omega)
  have htotC : NumberField.IsTotallyComplex K :=
    NumberField.nrRealPlaces_eq_zero_iff.mp
      (by
        have hsum := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
        omega)
  have hcomp : NumberField.InfinitePlace.IsComplex (NumberField.InfinitePlace.mk φ) :=
    htotC.isComplex (NumberField.InfinitePlace.mk φ)
  have hisR : NumberField.ComplexEmbedding.IsReal φ :=
    NumberField.ComplexEmbedding.isReal_iff.mpr
      (RingHom.ext fun x ↦ Complex.conj_eq_iff_im.mpr (hreal x))
  have hmkR : (NumberField.InfinitePlace.mk φ).IsReal :=
    NumberField.InfinitePlace.isReal_mk_iff.mpr hisR
  rw [NumberField.InfinitePlace.isComplex_iff] at hcomp
  rw [NumberField.InfinitePlace.isReal_iff] at hmkR
  exact hcomp hmkR

/-- When `K` is an imaginary quadratic number field (`NumberField.discr K < 0`) embedded into a CM
field `E` via `ιK`, complex conjugation `cmConjAut E` does not fix `ιK(K)`. -/
theorem cmConjAut_notMem_cmInflatedSubgroup
    {K E : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    (hdiscr : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E) :
    cmConjAut E ∉ cmInflatedSubgroup ιK := by
  intro hmem
  have instNE : Nonempty (E →+* ℂ) := inferInstance
  let φE : E →+* ℂ := Classical.choice instNE
  let φK : K →+* ℂ := φE.comp ιK.toRingHom
  obtain ⟨x, hxim⟩ := exists_complex_im_ne_zero_of_discr_lt_zero K hdiscr φK
  have hfix : φE (cmConjAut E (ιK x)) = φK x := congrArg φE (hmem x)
  rw [cmConjAut_apply, NumberField.IsCMField.complexEmbedding_complexConj] at hfix
  exact hxim (Complex.conj_eq_iff_im.mp hfix)

/-- **Reflex Partner Coset Duality**: for an imaginary quadratic subfield `ιK : K →ₐ[ℚ] E` of a CM
field `E` and any `τ ∈ cmInflatedSubgroup ιK`, `cmReflexPartner ιK τ σ` lies in
`cmInflatedSubgroup ιK` if and only if `σ ∉ cmInflatedSubgroup ιK`. -/
theorem cmReflexPartner_mem_cmInflatedSubgroup_iff
    {K E : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    (hdiscr : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    {τ : E ≃ₐ[ℚ] E} (hτ : τ ∈ cmInflatedSubgroup ιK) (σ : E ≃ₐ[ℚ] E) :
    cmReflexPartner ιK τ σ ∈ cmInflatedSubgroup ιK ↔ σ ∉ cmInflatedSubgroup ιK := by
  have instNE : Nonempty (E →+* ℂ) := inferInstance
  let φE : E →+* ℂ := Classical.choice instNE
  let φK : K →+* ℂ := φE.comp ιK.toRingHom
  obtain ⟨x, hxim⟩ := exists_complex_im_ne_zero_of_discr_lt_zero K hdiscr φK
  have hx_not_rat : ∀ q : ℚ, algebraMap ℚ K q ≠ x := fun q hq ↦ hxim <| by
    rw [← hq]
    change (φE (ιK (algebraMap ℚ K q))).im = 0
    rw [AlgHom.commutes, eq_ratCast, map_ratCast, Complex.ratCast_im]
  have hli : LinearIndependent ℚ ![1, x] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      have ha0 : algebraMap ℚ K a = 0 := by simpa [Algebra.smul_def] using hab
      exact ⟨(map_eq_zero _).mp ha0, rfl⟩
    · refine absurd (?_ : algebraMap ℚ K (-a / b) = x) (hx_not_rat (-a / b))
      have h1 : algebraMap ℚ K a + algebraMap ℚ K b * x = 0 := by
        simpa [Algebra.smul_def] using hab
      have hbK : algebraMap ℚ K b ≠ 0 := (map_ne_zero _).mpr hb
      rw [map_div₀, map_neg]
      field_simp [hbK]
      linear_combination -h1
  have hrng : Set.range ![1, x] = {1, x} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  have hspan : Submodule.span ℚ ({1, x} : Set K) = ⊤ := by
    rw [← hrng]
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, Algebra.IsQuadraticExtension.finrank_eq_two ℚ K]
  have hfix_iff : ∀ g : E ≃ₐ[ℚ] E, g ∈ cmInflatedSubgroup ιK ↔ g (ιK x) = ιK x := fun g ↦
    ⟨fun hg ↦ hg x, fun hgx y ↦ by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp (hspan.symm ▸ Submodule.mem_top : y ∈ _)
      simp only [Algebra.smul_def, map_add, map_mul, map_one, AlgHom.commutes, AlgEquiv.commutes,
        hgx]⟩
  obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.mp (hspan.symm ▸ Submodule.mem_top : x ^ 2 ∈ _)
  have hquad_E : ∀ g : E ≃ₐ[ℚ] E,
      (g (ιK x)) ^ 2 = algebraMap ℚ E p + algebraMap ℚ E q * g (ιK x) := fun g ↦ by
    simpa [Algebra.smul_def, map_pow, map_add, map_mul, map_one, AlgHom.commutes,
      AlgEquiv.commutes] using congrArg (fun z ↦ g (ιK z)) hpq.symm
  have hdichot : ∀ g : E ≃ₐ[ℚ] E,
      g (ιK x) = ιK x ∨ g (ιK x) = algebraMap ℚ E q - ιK x := fun g ↦ by
    have h1x : (1 : E ≃ₐ[ℚ] E) (ιK x) = ιK x := rfl
    have hq1 := hquad_E 1
    rw [h1x] at hq1
    have hprod : (g (ιK x) - ιK x) * (g (ιK x) + ιK x - algebraMap ℚ E q) = 0 := by
      linear_combination hquad_E g - hq1
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (by linear_combination h2)
  have hc_ne : cmConjAut E (ιK x) ≠ ιK x :=
    mt (hfix_iff (cmConjAut E)).mpr (cmConjAut_notMem_cmInflatedSubgroup hdiscr ιK)
  have hc_val : cmConjAut E (ιK x) = algebraMap ℚ E q - ιK x :=
    (hdichot (cmConjAut E)).resolve_left hc_ne
  rw [hfix_iff, hfix_iff]
  constructor
  · intro hpart hσx
    have hev : (cmReflexPartner ιK τ σ) (ιK x) = τ (σ⁻¹ (cmConjAut E (ιK x))) := rfl
    have h1 : σ⁻¹ (cmConjAut E (ιK x)) = ιK x :=
      τ.injective (hev.symm.trans (hpart.trans (hτ x).symm))
    have h2 : σ (σ⁻¹ (cmConjAut E (ιK x))) = cmConjAut E (ιK x) := by
      change (σ * σ⁻¹) (cmConjAut E (ιK x)) = _
      rw [mul_inv_cancel, AlgEquiv.one_apply]
    exact hc_ne (h2.symm.trans ((congrArg σ h1).trans hσx))
  · intro hσ_ne
    have hσ_val : σ (ιK x) = cmConjAut E (ιK x) :=
      ((hdichot σ).resolve_left hσ_ne).trans hc_val.symm
    have hinv : σ⁻¹ (cmConjAut E (ιK x)) = ιK x :=
      σ.injective (by simpa using hσ_val.symm)
    change τ (σ⁻¹ (cmConjAut E (ιK x))) = ιK x
    rw [hinv, hτ x]

/-- Finite-place unramifiedness of a CM extension $E / E^+$: for every maximal prime ideal
`P : HeightOneSpectrum (𝓞 E)`, complex conjugation `RingOfIntegers.mapAlgEquiv (cmConjAut E)` does
not lie in the inertia subgroup `P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E))`. -/
@[expose] def IsCMUnramifiedExtension (E : Type*) [Field E] [NumberField E] [IsCMField E] : Prop :=
  ∀ P : HeightOneSpectrum (𝓞 E),
    RingOfIntegers.mapAlgEquiv (cmConjAut E) ∉ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E))

/-- Definitional unfolding of `IsCMUnramifiedExtension`. -/
theorem isCMUnramifiedExtension_def (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    IsCMUnramifiedExtension E ↔
      ∀ P : HeightOneSpectrum (𝓞 E),
        RingOfIntegers.mapAlgEquiv (cmConjAut E) ∉ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) :=
  Iff.rfl

/-- **Coprime Imaginary-Difference Criterion for `IsCMUnramifiedExtension`** (after Washington,
*Introduction to Cyclotomic Fields*, Springer GTM **83**, 2nd ed., 1997, Proposition 2.15): if
`𝓞 E` contains two elements `α₁, α₂` whose conjugation differences satisfy `(c(α₁) - α₁)² = -m₁`
and `(c(α₂) - α₂)² = -m₂` for coprime integers `m₁, m₂ : ℕ`, then `IsCMUnramifiedExtension E`
holds. -/
theorem isCMUnramifiedExtension_of_coprime_conj_diff
    (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) (α₁ α₂ : 𝓞 E)
    (h₁ : (RingOfIntegers.mapAlgEquiv (cmConjAut E) α₁ - α₁) ^ 2 = -(m₁ : 𝓞 E))
    (h₂ : (RingOfIntegers.mapAlgEquiv (cmConjAut E) α₂ - α₂) ^ 2 = -(m₂ : 𝓞 E)) :
    IsCMUnramifiedExtension E := by
  intro P hmem
  have hd₁ : RingOfIntegers.mapAlgEquiv (cmConjAut E) α₁ - α₁ ∈ P.asIdeal :=
    Ideal.mem_inertia.mp hmem α₁
  have hd₂ : RingOfIntegers.mapAlgEquiv (cmConjAut E) α₂ - α₂ ∈ P.asIdeal :=
    Ideal.mem_inertia.mp hmem α₂
  have hm₁ : (m₁ : 𝓞 E) ∈ P.asIdeal := by
    have hsq : (RingOfIntegers.mapAlgEquiv (cmConjAut E) α₁ - α₁) ^ 2 ∈ P.asIdeal := by
      rw [sq]
      exact P.asIdeal.mul_mem_left _ hd₁
    rw [h₁] at hsq
    simpa using P.asIdeal.neg_mem hsq
  have hm₂ : (m₂ : 𝓞 E) ∈ P.asIdeal := by
    have hsq : (RingOfIntegers.mapAlgEquiv (cmConjAut E) α₂ - α₂) ^ 2 ∈ P.asIdeal := by
      rw [sq]
      exact P.asIdeal.mul_mem_left _ hd₂
    rw [h₂] at hsq
    simpa using P.asIdeal.neg_mem hsq
  have hbez := congrArg (Int.cast : ℤ → 𝓞 E) (Nat.gcd_eq_gcd_ab m₁ m₂)
  rw [hcop.gcd_eq_one] at hbez
  simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hbez
  have hone : (1 : 𝓞 E) ∈ P.asIdeal := by
    rw [hbez]
    exact P.asIdeal.add_mem (P.asIdeal.mul_mem_right _ hm₁) (P.asIdeal.mul_mem_right _ hm₂)
  exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hone isUnit_one)

private theorem cmConjAut_root_of_unity_inv
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {ζ : E} {n : ℕ}
    (hn : 0 < n) (hpow : ζ ^ n = 1) :
    cmConjAut E ζ * ζ = 1 := by
  have instNE : Nonempty (E →+* ℂ) := inferInstance
  let φ : E →+* ℂ := Classical.choice instNE
  have hnorm_pow : ‖φ ζ‖ ^ n = 1 := by
    rw [← norm_pow, ← map_pow, hpow, map_one, norm_one]
  have hnorm1 : ‖φ ζ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp hnorm_pow
  apply φ.injective
  rw [map_mul, map_one, cmConjAut_apply, NumberField.IsCMField.complexEmbedding_complexConj,
    mul_comm, Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq, hnorm1, one_pow]

/-- **Base-Case Witness (`0`-Axiom)**: the biquadratic cyclotomic CM field
$\mathbb{Q}(\zeta_{12}) = \mathbb{Q}(i, \sqrt{-3})$ (`CyclotomicField 12 ℚ`, divisible by two
distinct primes `2` and `3`) is unramified over its maximal totally real subfield
$\mathbb{Q}(\sqrt{3})$ at all finite places. -/
theorem isCMUnramifiedExtension_cyclotomicTwelve :
    let instCM : IsCMField (CyclotomicField 12 ℚ) :=
      NumberField.IsCMField.of_cyclotomicField 12 (by decide)
    IsCMUnramifiedExtension (CyclotomicField 12 ℚ) := by
  let E := CyclotomicField 12 ℚ
  let instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  let instCM : IsCMField E := NumberField.IsCMField.of_cyclotomicField 12 (by decide)
  have hζ₁₂ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 12 ℚ E) 12 :=
    IsCyclotomicExtension.zeta_spec 12 ℚ E
  let ζ : E := IsCyclotomicExtension.zeta 12 ℚ E
  let i₄ : E := ζ ^ 3
  let ω₃ : E := ζ ^ 4
  have hi₄_prim : IsPrimitiveRoot i₄ 4 := hζ₁₂.pow (by decide) (by norm_num : 12 = 4 * 3)
  have hω₃_prim : IsPrimitiveRoot ω₃ 3 := hζ₁₂.pow (by decide) (by norm_num : 12 = 3 * 4)
  have hi₄_sq : i₄ ^ 2 = -1 := by
    have h4 := hi₄_prim.pow_eq_one
    have hne : i₄ ^ 2 - 1 ≠ 0 :=
      sub_ne_zero.mpr (hi₄_prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
    have hfac : (i₄ ^ 2 - 1) * (i₄ ^ 2 + 1) = 0 := by linear_combination h4
    linear_combination (mul_eq_zero.mp hfac).resolve_left hne
  have hω₃_sum : 1 + ω₃ + ω₃ ^ 2 = 0 := by
    have hg := hω₃_prim.geom_sum_eq_zero (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at hg
    exact hg
  let α₁ : 𝓞 E := ⟨i₄, hi₄_prim.isIntegral (by decide)⟩
  let α₂ : 𝓞 E := ⟨ω₃, hω₃_prim.isIntegral (by decide)⟩
  have hc₁ : cmConjAut E i₄ = -i₄ := by
    have hmul := cmConjAut_root_of_unity_inv (by decide : 0 < 4) hi₄_prim.pow_eq_one
    linear_combination -i₄ * hmul + cmConjAut E i₄ * hi₄_sq
  have hc₂ : cmConjAut E ω₃ = ω₃ ^ 2 := by
    have hmul := cmConjAut_root_of_unity_inv (by decide : 0 < 3) hω₃_prim.pow_eq_one
    have hcube := hω₃_prim.pow_eq_one
    linear_combination ω₃ ^ 2 * hmul - cmConjAut E ω₃ * hcube
  have hsq₁ : (RingOfIntegers.mapAlgEquiv (cmConjAut E) α₁ - α₁) ^ 2 = -(4 : 𝓞 E) := by
    apply Subtype.ext
    change ((cmConjAut E i₄ - i₄) ^ 2 : E) = -(4 : E)
    rw [hc₁]
    linear_combination 4 * hi₄_sq
  have hsq₂ : (RingOfIntegers.mapAlgEquiv (cmConjAut E) α₂ - α₂) ^ 2 = -(3 : 𝓞 E) := by
    apply Subtype.ext
    change ((cmConjAut E ω₃ - ω₃) ^ 2 : E) = -(3 : E)
    rw [hc₂]
    have hcube := hω₃_prim.pow_eq_one
    linear_combination (ω₃ - 2) * hcube + hω₃_sum
  exact isCMUnramifiedExtension_of_coprime_conj_diff E (m₁ := 4) (m₂ := 3) (by decide)
    α₁ α₂ hsq₁ hsq₂

/-- **Hypothesis-Sharpness Counterexample (`0`-Axiom)**: when only a single prime ramifies over
`ℚ`, the Gaussian cyclotomic CM field $\mathbb{Q}(\zeta_4) = \mathbb{Q}(i)$ (`CyclotomicField 4 ℚ`)
ramifies at `(1 - i)` over its maximal totally real subfield `ℚ`, refuting
`IsCMUnramifiedExtension (CyclotomicField 4 ℚ)`. -/
theorem not_isCMUnramifiedExtension_cyclotomicFour :
    let _instCM : IsCMField (CyclotomicField 4 ℚ) :=
      NumberField.IsCMField.of_cyclotomicField 4 (by decide)
    ¬ IsCMUnramifiedExtension (CyclotomicField 4 ℚ) := by
  intro _instCM hur
  let E := CyclotomicField 4 ℚ
  have instFact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let instCyc : IsCyclotomicExtension {2 ^ 2} ℚ E := CyclotomicField.isCyclotomicExtension 4 ℚ
  let instCM : IsCMField E := _instCM
  let ζ : E := IsCyclotomicExtension.zeta (2 ^ 2) ℚ E
  have hζ : IsPrimitiveRoot ζ (2 ^ 2) := IsCyclotomicExtension.zeta_spec (2 ^ 2) ℚ E
  have hζ_sq : ζ ^ 2 = -1 := by
    have h4 := hζ.pow_eq_one
    have hne : ζ ^ 2 - 1 ≠ 0 :=
      sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide))
    have hfac : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination h4
    linear_combination (mul_eq_zero.mp hfac).resolve_left hne
  have hcζ : cmConjAut E ζ = -ζ := by
    have hmul := cmConjAut_root_of_unity_inv (by decide : 0 < 4) hζ.pow_eq_one
    linear_combination -ζ * hmul + cmConjAut E ζ * hζ_sq
  let iO : 𝓞 E := ⟨ζ, hζ.isIntegral (by decide)⟩
  let πO : 𝓞 E := 1 - iO
  have hπ_prod : πO * (1 + iO) = (2 : 𝓞 E) := by
    apply Subtype.ext
    change (1 - ζ) * (1 + ζ) = (2 : E)
    linear_combination -hζ_sq
  have hπ_not_unit : ¬ IsUnit πO := by
    intro hu
    have h2_unit : IsUnit (2 : 𝓞 E) := by
      have hconj_π : RingOfIntegers.mapAlgEquiv (cmConjAut E) πO = 1 + iO := by
        apply Subtype.ext
        change cmConjAut E (1 - ζ) = 1 + ζ
        rw [map_sub, map_one, hcζ, sub_neg_eq_add]
      have hu2 : IsUnit (πO * (1 + iO)) := by
        rw [← hconj_π]
        exact hu.mul (hu.map (RingOfIntegers.mapAlgEquiv (cmConjAut E)).toRingHom)
      rwa [hπ_prod] at hu2
    obtain ⟨v, hv⟩ := h2_unit
    have hmul_inv : ((v⁻¹ : (𝓞 E)ˣ) : E) * (2 : E) = 1 := by
      have h1 := congrArg (algebraMap (𝓞 E) E) v.inv_mul
      change ((v⁻¹ : (𝓞 E)ˣ) : E) * ((v : (𝓞 E)ˣ) : E) = 1 at h1
      rwa [hv] at h1
    have hhalf_eq : algebraMap ℚ E (1 / 2 : ℚ) = (((v⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E) := by
      rw [map_div₀, map_one, map_ofNat]
      linear_combination -hmul_inv * (1 / 2 : E)
    have hhalf_intE : IsIntegral ℤ (algebraMap ℚ E (1 / 2 : ℚ)) :=
      hhalf_eq ▸ ((v⁻¹ : (𝓞 E)ˣ) : 𝓞 E).2
    have hhalf_intQ : IsIntegral ℤ (1 / 2 : ℚ) := isIntegral_algebraMap_iff.mp hhalf_intE
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hhalf_intQ
    have hm2 : 2 * m = 1 := Int.cast_injective (α := ℚ) <| by
      rw [Int.cast_mul, Int.cast_ofNat, Int.cast_one, ← eq_intCast (algebraMap ℤ ℚ) m, hm]
      norm_num
    omega
  obtain ⟨M, hM_max, hπM⟩ := Ideal.exists_le_maximal (Ideal.span {πO})
    (Ideal.span_singleton_ne_top hπ_not_unit)
  have hπ_mem : πO ∈ M := hπM (Ideal.subset_span (Set.mem_singleton πO))
  have h2_mem : (2 : 𝓞 E) ∈ M := hπ_prod ▸ M.mul_mem_right (1 + iO) hπ_mem
  have hM_ne_bot : M ≠ ⊥ := fun hbot ↦
    absurd (congrArg (algebraMap (𝓞 E) E) (hbot ▸ h2_mem : (2 : 𝓞 E) ∈ (⊥ : Ideal (𝓞 E))))
      (by norm_num)
  let P : HeightOneSpectrum (𝓞 E) := ⟨M, hM_max.isPrime, hM_ne_bot⟩
  have hclosure := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow hζ
  have hadj_le : Algebra.adjoin ℤ ({ζ} : Set E) ≤ integralClosure ℤ E :=
    Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (hζ.isIntegral (by decide)))
  refine hur P (Ideal.mem_inertia.mpr fun x ↦ ?_)
  obtain ⟨y, hy⟩ := hclosure.isIntegral_iff.mp x.2
  have hy_val : (y : E) = (x : E) := hy
  have hind : ∀ z ∈ Algebra.adjoin ℤ ({ζ} : Set E),
      ∀ x_z : 𝓞 E, (x_z : E) = z →
        RingOfIntegers.mapAlgEquiv (cmConjAut E) x_z - x_z ∈ P.asIdeal := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem w hw =>
      rcases Set.mem_singleton_iff.mp hw with rfl
      intro x_z hxz
      rw [show x_z = iO from Subtype.ext hxz]
      have hdiff : RingOfIntegers.mapAlgEquiv (cmConjAut E) iO - iO = -(2 : 𝓞 E) * iO :=
        Subtype.ext <| by
          change cmConjAut E ζ - ζ = -2 * ζ
          rw [hcζ]
          ring
      rw [hdiff, neg_mul]
      exact P.asIdeal.neg_mem (P.asIdeal.mul_mem_right iO h2_mem)
    | algebraMap m =>
      intro x_z hxz
      have hm_eq : (x_z : E) = ((m : 𝓞 E) : E) := by
        rw [hxz, eq_intCast]
        rfl
      rw [Subtype.ext hm_eq, map_intCast, sub_self]
      exact P.asIdeal.zero_mem
    | add a b ha hb iha ihb =>
      intro x_z hxz
      let xa : 𝓞 E := ⟨a, hadj_le ha⟩
      let xb : 𝓞 E := ⟨b, hadj_le hb⟩
      rw [show x_z = xa + xb from Subtype.ext hxz, map_add,
        show RingOfIntegers.mapAlgEquiv (cmConjAut E) xa +
          RingOfIntegers.mapAlgEquiv (cmConjAut E) xb - (xa + xb) =
          (RingOfIntegers.mapAlgEquiv (cmConjAut E) xa - xa) +
            (RingOfIntegers.mapAlgEquiv (cmConjAut E) xb - xb) by ring]
      exact P.asIdeal.add_mem (iha xa rfl) (ihb xb rfl)
    | mul a b ha hb iha ihb =>
      intro x_z hxz
      let xa : 𝓞 E := ⟨a, hadj_le ha⟩
      let xb : 𝓞 E := ⟨b, hadj_le hb⟩
      rw [show x_z = xa * xb from Subtype.ext hxz, map_mul,
        show RingOfIntegers.mapAlgEquiv (cmConjAut E) xa *
          RingOfIntegers.mapAlgEquiv (cmConjAut E) xb - xa * xb =
          RingOfIntegers.mapAlgEquiv (cmConjAut E) xa *
            (RingOfIntegers.mapAlgEquiv (cmConjAut E) xb - xb) +
          (RingOfIntegers.mapAlgEquiv (cmConjAut E) xa - xa) * xb by ring]
      exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ (ihb xb rfl))
        (P.asIdeal.mul_mem_right _ (iha xa rfl))
  exact hind y.1 y.2 x hy_val.symm

private theorem log_succ_le_stirling_diff (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤
      (((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) - ((k : ℝ) + 1)) -
        ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hlog_inv : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
  rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog_inv
  have hmul := mul_le_mul_of_nonneg_left hlog_inv hk1_pos.le
  have hsimp : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) - 1) = -1 := by
    field_simp [hk1_pos.ne']
    ring
  linarith

private theorem log_factorial_le_stirling_nat (n : ℕ) :
    Real.log ((Nat.factorial n : ℕ) : ℝ) ≤
      (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1)) + 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [zero_add, Nat.factorial_one, Nat.cast_one, Real.log_one]
      rw [show (1 : ℝ) + 1 = 2 by norm_num]
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    · have hm1 : 1 ≤ m + 1 := by omega
      have hpos1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hpos2 : ((Nat.factorial m : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hpos1 hpos2]
      have hstep := log_succ_le_stirling_diff (m + 1) hm1
      push_cast at hstep ⊢
      linarith

/-- **Factorial Stirling Upper Bound (`0`-Axiom)**: for every real `1 ≤ a`,
`log(⌊a⌋₊ !) ≤ (a log a - a) + 2 * (1 + log(1 + a))`. -/
theorem log_natFactorial_floor_le_stirling {a : ℝ} (ha : 1 ≤ a) :
    Real.log ((Nat.factorial ⌊a⌋₊ : ℕ) : ℝ) ≤
      (a * Real.log a - a) + 2 * (1 + Real.log (1 + a)) := by
  set n := ⌊a⌋₊
  have hn_le : (n : ℝ) ≤ a := Nat.floor_le (by linarith)
  have ha_lt : a < (n : ℝ) + 1 := Nat.lt_floor_add_one a
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have ha_pos : (0 : ℝ) < a := by linarith
  have hfact := log_factorial_le_stirling_nat n
  have hlog_le : Real.log ((n : ℝ) + 1) ≤ Real.log (1 + a) :=
    Real.log_le_log hn1_pos (by linarith)
  have hdiff : (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1)) -
      (a * Real.log a - a) ≤ Real.log (1 + a) := by
    have h1 : ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - a * Real.log a =
        ((n : ℝ) + 1 - a) * Real.log ((n : ℝ) + 1) + a * Real.log (((n : ℝ) + 1) / a) := by
      rw [Real.log_div hn1_pos.ne' ha_pos.ne']
      ring
    have h2 : a * Real.log (((n : ℝ) + 1) / a) ≤ (n : ℝ) + 1 - a := by
      have hl := Real.log_le_sub_one_of_pos (div_pos hn1_pos ha_pos)
      have hm := mul_le_mul_of_nonneg_left hl ha_pos.le
      have hs : a * (((n : ℝ) + 1) / a - 1) = (n : ℝ) + 1 - a := by
        field_simp [ha_pos.ne']
      linarith
    have h3 : ((n : ℝ) + 1 - a) * Real.log ((n : ℝ) + 1) ≤ 1 * Real.log (1 + a) := by
      have hnn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hd_nn : 0 ≤ (n : ℝ) + 1 - a := by linarith
      have hd_le1 : (n : ℝ) + 1 - a ≤ 1 := by linarith
      nlinarith
    linarith
  have hlog1a_nn : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
  linarith

private theorem quad_dirichletChars_finite (N : ℕ) [NeZero N] :
    {χ : DirichletCharacter ℂ N | χ ^ 2 = 1}.Finite := by
  let enc : {χ : DirichletCharacter ℂ N // χ ^ 2 = 1} → (ZMod N → Fin 3) :=
    fun χ x ↦ if χ.1 x = 1 then 0 else if χ.1 x = -1 then 1 else 2
  have hinj : Function.Injective enc := by
    intro ⟨χ₁, h₁⟩ ⟨χ₂, h₂⟩ heq
    apply Subtype.ext
    apply MulChar.ext'
    intro x
    have hx := congrFun heq x
    dsimp only [enc] at hx
    by_cases hu : IsUnit x
    · obtain ⟨u, rfl⟩ := hu
      have hs₁ : (χ₁ (u : ZMod N)) ^ 2 = 1 := by
        have h := DFunLike.congr_fun h₁ (u : ZMod N)
        rwa [MulChar.pow_apply_coe, MulChar.one_apply_coe] at h
      have hs₂ : (χ₂ (u : ZMod N)) ^ 2 = 1 := by
        have h := DFunLike.congr_fun h₂ (u : ZMod N)
        rwa [MulChar.pow_apply_coe, MulChar.one_apply_coe] at h
      have hne1m1 : (1 : ℂ) ≠ -1 := by norm_num
      rcases sq_eq_one_iff.mp hs₁ with hp₁ | hn₁
      · rcases sq_eq_one_iff.mp hs₂ with hp₂ | hn₂
        · exact hp₁.trans hp₂.symm
        · simp only [hp₁, hn₂, ↓reduceIte, hne1m1.symm] at hx
          exact absurd hx (by decide)
      · rcases sq_eq_one_iff.mp hs₂ with hp₂ | hn₂
        · simp only [hn₁, hp₂, ↓reduceIte, hne1m1.symm] at hx
          exact absurd hx (by decide)
        · exact hn₁.trans hn₂.symm
    · rw [MulChar.map_nonunit χ₁ hu, MulChar.map_nonunit χ₂ hu]
  have instFin : Finite {χ : DirichletCharacter ℂ N // χ ^ 2 = 1} := Finite.of_injective enc hinj
  exact Set.toFinite _

private theorem exists_char_zero_free_ball {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    (χ : DirichletCharacter ℂ N) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      (χ.IsPrimitive → ∀ β : ℝ, 1 - δ < β → β < 1 → χ.LFunction (β : ℂ) ≠ 0) := by
  by_cases hprim : χ.IsPrimitive
  · have hne1 : χ ≠ 1 := by
      intro h1
      have hc : χ.conductor = 1 := h1 ▸ DirichletCharacter.conductor_one
      rw [DirichletCharacter.isPrimitive_def] at hprim
      omega
    have hcont : ContinuousAt χ.LFunction 1 :=
      (DirichletCharacter.differentiable_LFunction hne1 1).continuousAt
    have h1_ne : χ.LFunction 1 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne1)
        (by norm_num : (1 : ℝ) ≤ (1 : ℂ).re)
    obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne h1_ne)
    refine ⟨min r (1 / 2), lt_min hr0 (by norm_num), min_le_right _ _, fun _ β hlo hhi ↦ ?_⟩
    apply hball
    rw [Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith [min_le_left r (1 / 2)]
  · exact ⟨1 / 2, by norm_num, le_rfl, fun hp ↦ absurd hp hprim⟩

/-- **Finite-Modulus Quadratic Real-Zero-Free Interval Near `s = 1` (`0`-Axiom)**: for every
modulus bound `M_bound : ℕ`, finiteness of quadratic characters and nonvanishing at `s = 1` yield a
uniform `δ ∈ (0, 1 / 2]` such that no primitive quadratic character of conductor `2 ≤ N ≤ M_bound`
vanishes on `(1 - δ, 1)`. -/
theorem exists_quad_real_zero_free_interval_le (M_bound : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N),
        2 ≤ N → N ≤ M_bound → χ.IsPrimitive → χ ^ 2 = 1 →
          ∀ β : ℝ, 1 - δ < β → β < 1 → χ.LFunction (β : ℂ) ≠ 0 := by
  classical
  induction M_bound with
  | zero =>
    exact ⟨1 / 2, by norm_num, le_rfl, fun _ h2 h0 ↦ absurd (h2.trans h0) (by decide)⟩
  | succ m ih =>
    obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hδ₀⟩ := ih
    by_cases hm2 : 2 ≤ m + 1
    · have instNZ : NeZero (m + 1) := ⟨by omega⟩
      have hfin := quad_dirichletChars_finite (m + 1)
      choose δ_c hδc_pos _ hδc using fun χ : hfin.toFinset ↦
        exists_char_zero_free_ball hm2 χ.1
      let S : Finset ℝ := insert δ₀ (Finset.univ.image δ_c)
      have hS_ne : S.Nonempty := ⟨δ₀, Finset.mem_insert_self _ _⟩
      let δ := S.inf' hS_ne id
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | himg
        · exact hδ₀_pos
        · obtain ⟨χ, _, rfl⟩ := Finset.mem_image.mp himg
          exact hδc_pos χ
      have hδ_le_δ₀ : δ ≤ δ₀ := Finset.inf'_le id (Finset.mem_insert_self _ _)
      refine ⟨δ, hδ_pos, hδ_le_δ₀.trans hδ₀_le, fun {N} _ χ h2 hle hprim hsq β hlo hhi ↦ ?_⟩
      rcases Nat.of_le_succ hle with hlt | rfl
      · exact hδ₀ χ h2 hlt hprim hsq β (by linarith) hhi
      · let χ_sub : hfin.toFinset := ⟨χ, hfin.mem_toFinset.mpr hsq⟩
        have hδ_le_c : δ ≤ δ_c χ_sub :=
          Finset.inf'_le id (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (mem_univ χ_sub)))
        exact hδc χ_sub hprim β (by linarith) hhi
    · refine ⟨δ₀, hδ₀_pos, hδ₀_le, fun {N} _ _ h2 hle ↦ ?_⟩
      omega

end InflatedCMAndStirling

/-! ### 2. Artin Frobenius–Inertia Cosets and Radical Degree Bounds -/

section ArtinAndCongruenceBridges

/-- Membership of `σ : E ≃ₐ[ℚ] E` in the arithmetic `p ^ i`-th Frobenius–inertia coset above a
rational prime `p`. -/
@[expose] def isPrimePowFrobeniusCoset (E : Type*) [Field E] [NumberField E] (p i : ℕ)
    (σ : E ≃ₐ[ℚ] E) : Prop :=
  ∃ (P : HeightOneSpectrum (𝓞 E)) (frob : E ≃ₐ[ℚ] E)
    (u : ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E))),
    (p : 𝓞 E) ∈ P.asIdeal ∧
    IsArithFrobAt ℤ frob P.asIdeal ∧
    u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) ∧
    RingOfIntegers.mapAlgEquiv σ = u * RingOfIntegers.mapAlgEquiv (frob ^ i)

/-- Definitional unfolding of `isPrimePowFrobeniusCoset`. -/
theorem isPrimePowFrobeniusCoset_def (E : Type*) [Field E] [NumberField E] (p i : ℕ)
    (σ : E ≃ₐ[ℚ] E) :
    isPrimePowFrobeniusCoset E p i σ ↔
      ∃ (P : HeightOneSpectrum (𝓞 E)) (frob : E ≃ₐ[ℚ] E)
        (u : ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E))),
        (p : 𝓞 E) ∈ P.asIdeal ∧
        IsArithFrobAt ℤ frob P.asIdeal ∧
        u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E)) ∧
        RingOfIntegers.mapAlgEquiv σ = u * RingOfIntegers.mapAlgEquiv (frob ^ i) :=
  Iff.rfl

/-- Order of the inertia subgroup at `p` in an abelian Galois number field `E / ℚ`. -/
@[expose] noncomputable def primeInertiaOrder (E : Type*) [Field E] [NumberField E] (p : ℕ) : ℕ :=
  Nat.card {u : E ≃ₐ[ℚ] E | ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal ∧
    RingOfIntegers.mapAlgEquiv u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E))}

/-- Definitional unfolding of `primeInertiaOrder`. -/
theorem primeInertiaOrder_def (E : Type*) [Field E] [NumberField E] (p : ℕ) :
    primeInertiaOrder E p =
      Nat.card {u : E ≃ₐ[ℚ] E | ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal ∧
        RingOfIntegers.mapAlgEquiv u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E))} :=
  rfl

private theorem exists_primeIdeal_above_prime (E : Type*) [Field E] [NumberField E] {p : ℕ}
    (hp : p.Prime) :
    ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal := by
  have hp_not_unit : ¬ IsUnit (p : 𝓞 E) := by
    rintro ⟨v, hv⟩
    have hmul_inv : ((v⁻¹ : (𝓞 E)ˣ) : E) * (p : E) = 1 := by
      have h1 := congrArg (algebraMap (𝓞 E) E) v.inv_mul
      change ((v⁻¹ : (𝓞 E)ˣ) : E) * ((v : (𝓞 E)ˣ) : E) = 1 at h1
      rwa [hv] at h1
    have hpE_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hinv_eq : algebraMap ℚ E (1 / (p : ℚ)) = (((v⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E) := by
      rw [map_div₀, map_one, map_natCast, div_eq_iff hpE_ne]
      exact hmul_inv.symm
    have hintE : IsIntegral ℤ (algebraMap ℚ E (1 / (p : ℚ))) := by
      rw [hinv_eq]
      exact ((v⁻¹ : (𝓞 E)ˣ) : 𝓞 E).2
    have hintQ : IsIntegral ℤ (1 / (p : ℚ)) := isIntegral_algebraMap_iff.mp hintE
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
    have hpm : (p : ℤ) * m = 1 := Int.cast_injective (α := ℚ) <| by
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_one, ← eq_intCast (algebraMap ℤ ℚ) m, hm]
      field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]
    exact hp.not_dvd_one (Int.ofNat_dvd.mp ⟨m, hpm.symm⟩)
  obtain ⟨M, hM_max, hpM⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 E)})
    (Ideal.span_singleton_ne_top hp_not_unit)
  have hp_mem : (p : 𝓞 E) ∈ M := hpM (Ideal.subset_span (Set.mem_singleton _))
  have hne_bot : M ≠ ⊥ := fun hbot ↦
    Nat.cast_ne_zero.mpr hp.ne_zero
      (congrArg (algebraMap (𝓞 E) E) (show (p : 𝓞 E) = 0 from Ideal.mem_bot.mp (hbot ▸ hp_mem)))
  exact ⟨⟨M, hM_max.isPrime, hne_bot⟩, hp_mem⟩

/-- For every rational prime `p`, the inertia locus at `p` contains `1` and has cardinality at
least `1`. -/
theorem one_le_primeInertiaOrder (E : Type*) [Field E] [NumberField E] {p : ℕ} (hp : p.Prime) :
    1 ≤ primeInertiaOrder E p := by
  obtain ⟨P, hpP⟩ := exists_primeIdeal_above_prime E hp
  have h1 : (1 : E ≃ₐ[ℚ] E) ∈ {u : E ≃ₐ[ℚ] E | ∃ P : HeightOneSpectrum (𝓞 E),
      (p : 𝓞 E) ∈ P.asIdeal ∧
        RingOfIntegers.mapAlgEquiv u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E))} :=
    ⟨P, hpP, Ideal.mem_inertia.mpr fun x ↦ by
      have hx : RingOfIntegers.mapAlgEquiv (1 : E ≃ₐ[ℚ] E) • x = x := Subtype.ext rfl
      rw [hx, sub_self]
      exact P.asIdeal.zero_mem⟩
  have _ : Nonempty {u : E ≃ₐ[ℚ] E | ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal ∧
      RingOfIntegers.mapAlgEquiv u ∈ P.asIdeal.inertia ((𝓞 E) ≃ₐ[𝓞 ℚ] (𝓞 E))} := ⟨⟨1, h1⟩⟩
  exact Nat.one_le_of_lt Nat.card_pos


/-- Canonical `ℚ`-algebra embedding `QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ` sending
`√(-3) ↦ 2 ζ₁₂⁴ + 1`. -/
@[expose] noncomputable def quadNeg3ToCyclotomicTwelve :
    QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ := by
  let E := CyclotomicField 12 ℚ
  let instCyc : IsCyclotomicExtension {12} ℚ E := CyclotomicField.isCyclotomicExtension 12 ℚ
  have hζ₁₂ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 12 ℚ E) 12 :=
    IsCyclotomicExtension.zeta_spec 12 ℚ E
  let ω₃ : E := (IsCyclotomicExtension.zeta 12 ℚ E) ^ 4
  have hω₃_prim : IsPrimitiveRoot ω₃ 3 := hζ₁₂.pow (by decide) (by norm_num : 12 = 3 * 4)
  let s : E := 2 * ω₃ + 1
  have hs_sq : s ^ 2 = -3 := by
    have hg := hω₃_prim.geom_sum_eq_zero (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at hg
    dsimp only [s]
    linear_combination 4 * hg
  exact
    { toFun := fun z ↦ algebraMap ℚ E z.re + algebraMap ℚ E z.im * s
      map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_mul' := fun x y ↦ by
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
          map_add, map_mul]
        have hmap_neg3 : algebraMap ℚ E ((-3 : ℤ) : ℚ) = -3 := by norm_num
        rw [hmap_neg3]
        linear_combination -(algebraMap ℚ E x.im * algebraMap ℚ E y.im) * hs_sq
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
        ring
      commutes' := fun q ↦ by simp }


/-- The squarefree radical $\mathrm{rad}(n) = \prod_{p \in \mathrm{primeFactors}(n)} p$ of a
natural number $n$ (equal to $1$ for $n \in \{0, 1\}$). -/
@[expose] def natRadical (n : ℕ) : ℕ :=
  n.primeFactors.prod id

/-- Definitional unfolding of `natRadical`. -/
theorem natRadical_def (n : ℕ) : natRadical n = n.primeFactors.prod id :=
  rfl

/-- Positivity `1 ≤ natRadical n` for every natural number `n`. -/
theorem one_le_natRadical (n : ℕ) : 1 ≤ natRadical n := by
  rw [natRadical_def]
  exact Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun p hp ↦
    (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- Prime divisibility characterization `p ∣ natRadical n ↔ p ∣ n` for `p.Prime` and `n ≠ 0`. -/
theorem prime_dvd_natRadical_iff {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ∣ natRadical n ↔ p ∣ n := by
  rw [natRadical_def]
  refine ⟨fun hdvd ↦ ?_, fun hpn ↦
    Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)⟩
  have hex : ∀ s : Finset ℕ, p ∣ s.prod id → ∃ q ∈ s, p ∣ q := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty =>
      intro h1
      exact absurd h1 hp.not_dvd_one
    | cons a s has ih =>
      rw [Finset.prod_cons]
      intro hmul
      rcases hp.dvd_mul.mp hmul with hpa | hps
      · exact ⟨a, Finset.mem_cons_self a s, hpa⟩
      · obtain ⟨q, hqs, hpq⟩ := ih hps
        exact ⟨q, Finset.mem_cons_of_mem hqs, hpq⟩
  obtain ⟨q, hq, hpq⟩ := hex n.primeFactors hdvd
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]
  exact (Nat.mem_primeFactors.mp hq).2.1

/-- Relative half-degree `[E^{H_sub} : K] = |Φ_K| / max 1 |H_sub|` of the abelian CM subfield fixed
by `H_sub ≤ cmInflatedSubgroup ιK`. -/
@[expose] noncomputable def descendedCmDegree {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E)) : ℕ :=
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  let H_fin := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ H_sub) (Classical.decPred _)
    (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
  let Φ_fin := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
    (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
  Φ_fin.card / max 1 H_fin.card

/-- Definitional unfolding of `descendedCmDegree`. -/
theorem descendedCmDegree_def {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E)) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    let H_fin := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ H_sub) (Classical.decPred _)
      (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
    let Φ_fin := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
      (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
    descendedCmDegree ιK H_sub = Φ_fin.card / max 1 H_fin.card :=
  rfl

/-- Whenever `H_sub ≤ cmInflatedSubgroup ιK`, `1 ≤ descendedCmDegree ιK H_sub`. -/
theorem one_le_descendedCmDegree {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) {H_sub : Subgroup (E ≃ₐ[ℚ] E)}
    (hH : H_sub ≤ cmInflatedSubgroup ιK) :
    1 ≤ descendedCmDegree ιK H_sub := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  set H_fin := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ H_sub) (Classical.decPred _)
    (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
  set Φ_fin := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
    (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
  have h1H : (1 : E ≃ₐ[ℚ] E) ∈ H_fin := by
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨@Finset.mem_univ _ instFT 1, H_sub.one_mem⟩
  have hH_pos : 1 ≤ H_fin.card := Finset.card_pos.mpr ⟨1, h1H⟩
  have hsub : H_fin ⊆ Φ_fin := fun σ hσ ↦ by
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hσ ⊢
    exact ⟨hσ.1, hH hσ.2⟩
  have hle : H_fin.card ≤ Φ_fin.card := Finset.card_le_card hsub
  rw [descendedCmDegree_def]
  change 1 ≤ Φ_fin.card / max 1 H_fin.card
  rw [max_eq_right hH_pos]
  exact Nat.div_pos hle hH_pos

/-- At `H_sub = cmInflatedSubgroup ιK`, `descendedCmDegree ιK (cmInflatedSubgroup ιK) = 1`. -/
@[scoped simp]
theorem descendedCmDegree_self {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) :
    descendedCmDegree ιK (cmInflatedSubgroup ιK) = 1 := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  set Φ_fin := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
    (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
  have h1 : (1 : E ≃ₐ[ℚ] E) ∈ Φ_fin := by
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨@Finset.mem_univ _ instFT 1, (cmInflatedSubgroup ιK).one_mem⟩
  have hpos : 1 ≤ Φ_fin.card := Finset.card_pos.mpr ⟨1, h1⟩
  rw [descendedCmDegree_def]
  change Φ_fin.card / max 1 Φ_fin.card = 1
  rw [max_eq_right hpos, Nat.div_self hpos]

/-- Set-theoretic Artin reciprocity Frobenius lift `(ZMod cond)ˣ → Gal(E / ℚ)` modulo `H_sub`. -/
@[expose] def IsArtinFrobeniusLift {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (cond : ℕ) : Prop :=
  ∃ artinRep : (ZMod cond)ˣ → (E ≃ₐ[ℚ] E),
    artinRep (-1) * (cmConjAut E)⁻¹ ∈ H_sub ∧
    (∀ u v : (ZMod cond)ˣ, artinRep (u * v) * (artinRep u * artinRep v)⁻¹ ∈ H_sub) ∧
    (∀ σ : E ≃ₐ[ℚ] E, ∃ u : (ZMod cond)ˣ, artinRep u * σ⁻¹ ∈ H_sub) ∧
    (∀ {p : ℕ}, p.Prime → ∀ (hcop : Nat.Coprime p cond) (σ : E ≃ₐ[ℚ] E),
      isPrimePowFrobeniusCoset E p 1 σ →
      artinRep (ZMod.unitOfCoprime p hcop) * σ⁻¹ ∈ H_sub)

end ArtinAndCongruenceBridges

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
