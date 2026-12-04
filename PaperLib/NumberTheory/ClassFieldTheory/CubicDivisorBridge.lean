/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GaussSum
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import TauCeti.NumberTheory.NumberField.ResidueDegree

import PaperLib.NumberTheory.ClassFieldTheory.CubicArtinClosure
import PaperLib.NumberTheory.ClassFieldTheory.CubicEulerFactors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.LFunction
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.PrimesOver

/-!
# Euler-Factor and Divisor-Sum Bridge in Cubic `S₃` Closures

This module turns the local Euler-factor identities and ramification dichotomies of
`CubicEulerFactors` into the global divisor-sum identity
`dedekindZetaCoeff K₁ n = ∑ d ∣ n, normCoeff F ψ d` (`n ≥ 1`), together with the integrality,
self-duality, integer-triviality, and conjugate-conductor support properties of the primitive cubic
Artin character `ψ` of `F = L^{A₃}` needed for weight-one modular forms.

## Main results

* `PaperLib.NumberField.dedekindZetaCoeff_eq_sum_divisors_normCoeff_cubic`:
  for all `n ≥ 1`,
  `(TauCeti.dedekindZetaCoeff K₁ n : ℂ) = ∑ d ∈ n.divisors, TauCeti.normCoeff F ... d`.
* `PaperLib.NumberField.cubic_artin_character_rayClass_props`:
  establishes `ψ.character ^ 2 ≠ 1`, triviality of the finite part on `ℤ`, conjugate-prime
  conductor support, and self-dual `normCoeff` values for `ψ`.

## References

* E. Hecke (1927), *Zur Theorie der elliptischen Modulfunktionen*, Math. Ann. 97, 210–242.
* T. Miyake (1989), *Modular Forms*, Springer, §4.8.
-/

public section
noncomputable section

open IsDedekindDomain NumberField TauCeti
open scoped nonZeroDivisors NumberField

namespace PaperLib.NumberField

section PowerSeriesAndArithmetic

private def invFactor (a : ℂ) (f : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ if f ∣ k then a ^ (k / f) else 0

private lemma one_sub_mul_invFactor (a : ℂ) {f : ℕ} (hf : 0 < f) :
    (1 - PowerSeries.C a * PowerSeries.X ^ f) * invFactor a f = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  simp only [invFactor, PowerSeries.coeff_mk]
  by_cases hk0 : k = 0
  · subst hk0
    have hnot : ¬ f ≤ 0 := not_le_of_gt hf
    simp [hnot]
  · simp only [hk0, ↓reduceIte]
    by_cases hfk : f ≤ k
    · simp only [hfk, ↓reduceIte]
      by_cases hdvd : f ∣ k
      · obtain ⟨m, rfl⟩ := hdvd
        have hm1 : 1 ≤ m := by
          by_contra hm
          have : m = 0 := by omega
          subst this
          simp at hk0
        have hdm1 : f ∣ f * (m - 1) := dvd_mul_right f (m - 1)
        have hdm : f ∣ f * m := dvd_mul_right f m
        rw [show f * m - f = f * (m - 1) by rw [Nat.mul_sub_one]]
        simp only [hdm, hdm1, ↓reduceIte]
        rw [Nat.mul_div_right m hf, Nat.mul_div_right (m - 1) hf, ← pow_succ',
          Nat.sub_add_cancel hm1, sub_self]
      · have hndvd_sub : ¬ f ∣ k - f := fun h ↦ hdvd (by
          rw [← Nat.sub_add_cancel hfk]
          exact dvd_add h (dvd_refl f))
        simp only [hdvd, hndvd_sub, ↓reduceIte, mul_zero, sub_zero]
    · simp only [hfk, ↓reduceIte]
      have hndvd : ¬ f ∣ k := fun h ↦
        hfk (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h)
      simp only [hndvd, ↓reduceIte, mul_zero, sub_zero]

private lemma ofPowerSeries_invFactor_eq_localArithmeticFactor
    {M : Type*} [Field M] [NumberField M]
    (w : TauCeti.IdealArithmeticFunction M)
    (hw_pow : ∀ P : HeightOneSpectrum (𝓞 M), ∀ m : ℕ,
      w (P.primeIdealPow m) = w ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ ^ m)
    {p : ℕ} (hp : p.Prime) (P : HeightOneSpectrum (𝓞 M))
    (hP_norm : Ideal.absNorm P.asIdeal = p ^ P.asIdeal.inertiaDeg (𝓞 ℚ)) :
    ArithmeticFunction.ofPowerSeries p
        (invFactor (w ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩)
          (P.asIdeal.inertiaDeg (𝓞 ℚ))) =
      w.localArithmeticFactor P := by
  classical
  ext n
  have hfpos : 0 < P.asIdeal.inertiaDeg (𝓞 ℚ) := Ideal.inertiaDeg_pos P.asIdeal (𝓞 ℚ)
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hpow : ∃ k : ℕ, p ^ k = n
    · obtain ⟨k, rfl⟩ := hpow
      rw [ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]
      simp only [invFactor, PowerSeries.coeff_mk]
      by_cases hdk : P.asIdeal.inertiaDeg (𝓞 ℚ) ∣ k
      · obtain ⟨m, hm⟩ := hdk
        have hdk' : P.asIdeal.inertiaDeg (𝓞 ℚ) ∣ k := ⟨m, hm⟩
        simp only [hdk', ↓reduceIte]
        rw [hm, Nat.mul_div_right m hfpos,
          show p ^ (P.asIdeal.inertiaDeg (𝓞 ℚ) * m) = Ideal.absNorm P.asIdeal ^ m by
            rw [hP_norm, pow_mul],
          TauCeti.IdealArithmeticFunction.localArithmeticFactor_apply_pow, hw_pow]
      · simp only [hdk, ↓reduceIte]
        open TauCeti.IdealArithmeticFunction in
        refine (localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq w P ?_).symm
        rintro ⟨m, hm⟩
        rw [hP_norm, ← pow_mul] at hm
        have heq := Nat.pow_right_injective hp.two_le hm
        exact hdk ⟨m, heq.symm⟩
    · rw [ArithmeticFunction.ofPowerSeries_apply hp.one_lt,
        Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ ↦ hpow ⟨k, hk⟩), Pi.zero_apply]
      open TauCeti.IdealArithmeticFunction in
      refine (localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq w P ?_).symm
      rintro ⟨m, hm⟩
      rw [hP_norm, ← pow_mul] at hm
      exact hpow ⟨P.asIdeal.inertiaDeg (𝓞 ℚ) * m, hm⟩

private lemma ofPowerSeries_invFactor_one_apply_pow
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ArithmeticFunction.ofPowerSeries p (invFactor 1 1) (p ^ k) = 1 := by
  rw [ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]
  simp [invFactor, PowerSeries.coeff_mk]

private lemma ratPrime_spectrum_of_natPrime (p : ℕ) (hp : p.Prime) :
    ∃ v₀ : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm v₀.asIdeal = p := by
  have : Fact p.Prime := ⟨hp⟩
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  let I : Ideal (𝓞 ℚ) := (Ideal.span {(p : ℤ)}).comap e.toRingHom
  have hI_max : I.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective
      (K := Ideal.span {(p : ℤ)})
  have hI_span : I = Ideal.span {(p : 𝓞 ℚ)} := by
    ext x
    rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨(k : 𝓞 ℚ), e.injective (by simpa [map_mul, map_intCast] using hk)⟩,
      fun ⟨k, hk⟩ ↦ ⟨e k, by simpa [map_mul, map_intCast] using congrArg e hk⟩⟩
  have hI_map : Ideal.map (e.symm : ℤ ≃+* 𝓞 ℚ) (Ideal.span {(p : ℤ)}) = I := by
    rw [hI_span, Ideal.map_span, Set.image_singleton]
    simp
  have hI_norm : Ideal.absNorm I = p := by
    rw [← hI_map, Ideal.absNorm_map_of_ringEquiv, Ideal.absNorm_span_singleton]
    simp
  have hI_ne0 : I ≠ ⊥ :=
    fun h0 ↦ hp.ne_zero (by rw [h0, Ideal.absNorm_bot] at hI_norm; exact hI_norm.symm)
  exact ⟨⟨I, hI_max.isPrime, hI_ne0⟩, hI_norm⟩

private lemma under_eq_of_natCast_mem {p : ℕ} (hp : p.Prime)
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) (hv₀ : Ideal.absNorm v₀.asIdeal = p)
    {M : Type*} [Field M] [NumberField M]
    (P' : HeightOneSpectrum (𝓞 M)) (hP' : (p : 𝓞 M) ∈ P'.asIdeal) :
    P'.asIdeal.under (𝓞 ℚ) = v₀.asIdeal := by
  have : Fact p.Prime := ⟨hp⟩
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  have hspan_max : (Ideal.span {(p : 𝓞 ℚ)} : Ideal (𝓞 ℚ)).IsMaximal := by
    have hmap : (Ideal.span {(p : ℤ)}).comap e.toRingHom = Ideal.span {(p : 𝓞 ℚ)} := by
      ext x
      rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨(k : 𝓞 ℚ), e.injective (by simpa [map_mul, map_intCast] using hk)⟩,
        fun ⟨k, hk⟩ ↦ ⟨e k, by simpa [map_mul, map_intCast] using congrArg e hk⟩⟩
    rw [← hmap]
    exact Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective
      (K := Ideal.span {(p : ℤ)})
  have hv₀_le : Ideal.span {(p : 𝓞 ℚ)} ≤ v₀.asIdeal :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hv₀ ▸ Ideal.absNorm_mem v₀.asIdeal))
  have hv₀_eq : v₀.asIdeal = Ideal.span {(p : 𝓞 ℚ)} :=
    (hspan_max.eq_of_le v₀.isPrime.ne_top hv₀_le).symm
  have hPu_isPrime : (P'.asIdeal.under (𝓞 ℚ)).IsPrime := (P'.under (𝓞 ℚ)).isPrime
  have hPu_le : Ideal.span {(p : 𝓞 ℚ)} ≤ P'.asIdeal.under (𝓞 ℚ) := by
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    change algebraMap (𝓞 ℚ) (𝓞 M) (p : 𝓞 ℚ) ∈ P'.asIdeal
    simpa using hP'
  rw [hv₀_eq]
  exact (hspan_max.eq_of_le hPu_isPrime.ne_top hPu_le).symm

private lemma unitaryIdealWeight_primeIdealPow {M : Type*} [Field M] [NumberField M]
    {𝔪 : TauCeti.GlobalNumberFields.Modulus M} (χ : TauCeti.GlobalNumberFields.RayClassCharacter 𝔪)
    (P : HeightOneSpectrum (𝓞 M)) (m : ℕ) :
    χ.toUnitaryIdealWeight.toIdealArithmeticFunction (P.primeIdealPow m) =
      (χ.toUnitaryIdealWeight.toIdealArithmeticFunction
        ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩) ^ m := by
  simp only [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply,
    TauCeti.GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
    HeightOneSpectrum.coe_primeIdealPow, map_pow]

end PowerSeriesAndArithmetic

section MainBridgeTheorems

/-- For every `n ≥ 1`, the Dedekind zeta coefficient `dedekindZetaCoeff K₁ n` of the cubic subfield
`K₁ = L^H` equals `∑ d ∈ n.divisors, normCoeff F ψ d`, where `ψ` is the primitive cubic Artin
ray-class character of `F = L^{A₃}`. -/
theorem dedekindZetaCoeff_eq_sum_divisors_normCoeff_cubic
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (eG : (L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin 3))
    (A₃ H : Subgroup (L ≃ₐ[ℚ] L))
    (hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6)
    (hcardA₃ : Nat.card A₃ = 3)
    (hcardH : Nat.card H = 2)
    (hA₃_mem : ∀ g : L ≃ₐ[ℚ] L, g ∈ A₃ ↔ Equiv.Perm.sign (eG g) = 1)
    (hA₃_norm : A₃.Normal)
    [IsAbelianGalois (IntermediateField.fixedField A₃) L]
    (ψ₀ : (L ≃ₐ[IntermediateField.fixedField A₃] L) →* ℂˣ)
    (hψ₀_inj : Function.Injective ψ₀) (hψ₀_cube : ψ₀ ^ 3 = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    let F := IntermediateField.fixedField A₃
    let K₁ := IntermediateField.fixedField H
    let ψ := TauCeti.ClassFieldTheory.primitiveArtinCharacter F L ψ₀
    (TauCeti.dedekindZetaCoeff K₁ n : ℂ) =
      ∑ d ∈ n.divisors,
        TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction d := by
  classical
  intro F K₁ ψ
  let wF : TauCeti.IdealArithmeticFunction F :=
    ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  let wK₁ : TauCeti.IdealArithmeticFunction K₁ := 1
  let lhsFn : ArithmeticFunction ℂ := TauCeti.normCoeff K₁ wK₁
  let rhsFn : ArithmeticFunction ℂ :=
    TauCeti.normCoeff F wF * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
  have hlhs_mult : lhsFn.IsMultiplicative :=
    TauCeti.IdealArithmeticFunction.IsMultiplicative.normCoeff
      TauCeti.IdealArithmeticFunction.isMultiplicative_one
  have hwF_mult : wF.IsMultiplicative :=
    TauCeti.UnitaryIdealWeight.isMultiplicative_toIdealArithmeticFunction _
  have hζ_mult : (ArithmeticFunction.zeta : ArithmeticFunction ℂ).IsMultiplicative := by
    refine ⟨by simp, fun {m n} _ ↦ ?_⟩
    by_cases hm : m = 0 <;> by_cases hn' : n = 0 <;> simp [hm, hn']
  have hrhs_mult : rhsFn.IsMultiplicative :=
    (TauCeti.IdealArithmeticFunction.IsMultiplicative.normCoeff hwF_mult).mul hζ_mult
  have heq_fn : lhsFn = rhsFn := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers lhsFn hlhs_mult rhsFn
      hrhs_mult]
    intro p k hp
    obtain ⟨v₀, hv₀⟩ := ratPrime_spectrum_of_natPrime p hp
    have hEul := (local_eulerFactor_and_ramification_at_ratPrime eG A₃ H hcardG hcardA₃ hcardH
      hA₃_mem hA₃_norm ψ₀ hψ₀_inj hψ₀_cube v₀).1
    let S₁ := IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 K₁)
    let SF := IsDedekindDomain.primesOverFinset v₀.asIdeal (𝓞 F)
    let Q₁ : Polynomial ℂ :=
      ∏ P' ∈ S₁, (1 - Polynomial.X ^ P'.inertiaDeg (𝓞 ℚ))
    let Q₂ : Polynomial ℂ :=
      (1 - Polynomial.X) *
        ∏ 𝔭 ∈ SF, (1 - Polynomial.C (ψ.character.toMultiplicativeIdealWeight 𝔭) *
          Polynomial.X ^ 𝔭.inertiaDeg (𝓞 ℚ))
    have hQ : Q₁ = Q₂ := by
      refine Polynomial.eq_of_infinite_eval_eq Q₁ Q₂ ?_
      let g : ℕ → ℂ := fun m ↦ ((p : ℂ)⁻¹) ^ (m + 1)
      have hginj : Function.Injective g := by
        intro a b hab
        have hnorm := congrArg norm hab
        simp only [g, norm_pow, norm_inv, Complex.norm_natCast] at hnorm
        have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp.pos)
        have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
        have hanti : StrictAnti (fun m : ℕ ↦ (p : ℝ)⁻¹ ^ (m + 1)) := fun x y hxy ↦
          pow_lt_pow_right_of_lt_one₀ hpos hlt1 (by omega)
        exact hanti.injective hnorm
      refine (Set.infinite_range_of_injective hginj).mono ?_
      rintro x ⟨m, rfl⟩
      have hs := hEul ((m + 1 : ℕ) : ℂ)
      have hx_p : (Ideal.absNorm v₀.asIdeal : ℂ) ^ (-((m + 1 : ℕ) : ℂ)) = g m := by
        dsimp only [g]
        rw [hv₀, Complex.cpow_neg, Complex.cpow_natCast, inv_pow]
      have hx_P' : ∀ P' ∈ S₁,
          (Ideal.absNorm P' : ℂ) ^ (-((m + 1 : ℕ) : ℂ)) = g m ^ P'.inertiaDeg (𝓞 ℚ) := by
        intro P' hP'
        have hP'mem := (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 K₁)).mp hP'
        have hP'p : P'.IsPrime := hP'mem.1
        have hP'l : P'.LiesOver v₀.asIdeal := hP'mem.2
        dsimp only [g]
        rw [← Ideal.absNorm_pow_inertiaDeg v₀.asIdeal P', hv₀, Nat.cast_pow,
          Complex.cpow_neg, Complex.cpow_natCast, ← pow_mul, mul_comm, pow_mul, inv_pow,
          inv_pow]
      have hx_𝔭 : ∀ 𝔭 ∈ SF,
          (Ideal.absNorm 𝔭 : ℂ) ^ (-((m + 1 : ℕ) : ℂ)) = g m ^ 𝔭.inertiaDeg (𝓞 ℚ) := by
        intro 𝔭 h𝔭
        have h𝔭mem := (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 F)).mp h𝔭
        have h𝔭p : 𝔭.IsPrime := h𝔭mem.1
        have h𝔭l : 𝔭.LiesOver v₀.asIdeal := h𝔭mem.2
        dsimp only [g]
        rw [← Ideal.absNorm_pow_inertiaDeg v₀.asIdeal 𝔭, hv₀, Nat.cast_pow,
          Complex.cpow_neg, Complex.cpow_natCast, ← pow_mul, mul_comm, pow_mul, inv_pow,
          inv_pow]
      have hL : (∏ P' ∈ S₁, (1 - (Ideal.absNorm P' : ℂ) ^ (-((m + 1 : ℕ) : ℂ)))⁻¹) =
          ∏ P' ∈ S₁, (1 - g m ^ P'.inertiaDeg (𝓞 ℚ))⁻¹ :=
        Finset.prod_congr rfl fun P' hP' ↦ by rw [hx_P' P' hP']
      have hR : (∏ 𝔭 ∈ SF, (1 - ψ.character.toMultiplicativeIdealWeight 𝔭 *
            (Ideal.absNorm 𝔭 : ℂ) ^ (-((m + 1 : ℕ) : ℂ)))⁻¹) =
          ∏ 𝔭 ∈ SF, (1 - ψ.character.toMultiplicativeIdealWeight 𝔭 *
            g m ^ 𝔭.inertiaDeg (𝓞 ℚ))⁻¹ :=
        Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ by rw [hx_𝔭 𝔭 h𝔭]
      have hs' : (∏ P' ∈ S₁, (1 - g m ^ P'.inertiaDeg (𝓞 ℚ))⁻¹) =
          (1 - g m)⁻¹ * ∏ 𝔭 ∈ SF,
            (1 - ψ.character.toMultiplicativeIdealWeight 𝔭 * g m ^ 𝔭.inertiaDeg (𝓞 ℚ))⁻¹ := by
        simpa only [← hL, ← hR, hx_p] using hs
      have hs'' : (∏ P' ∈ S₁, (1 - g m ^ P'.inertiaDeg (𝓞 ℚ)))⁻¹ =
          ((1 - g m) * ∏ 𝔭 ∈ SF,
            (1 - ψ.character.toMultiplicativeIdealWeight 𝔭 * g m ^ 𝔭.inertiaDeg (𝓞 ℚ)))⁻¹ := by
        simpa only [Finset.prod_inv_distrib, mul_inv] using hs'
      have hs''' := inv_inj.mp hs''
      change Q₁.eval (g m) = Q₂.eval (g m)
      simpa [Q₁, Q₂, Polynomial.eval_prod] using hs'''
    have hPS : Polynomial.coeToPowerSeries.ringHom Q₁ =
        Polynomial.coeToPowerSeries.ringHom Q₂ :=
      congrArg Polynomial.coeToPowerSeries.ringHom hQ
    have hQ₁_ps : Polynomial.coeToPowerSeries.ringHom Q₁ =
        ∏ P' ∈ S₁, (1 - PowerSeries.X ^ P'.inertiaDeg (𝓞 ℚ)) := by
      dsimp only [Q₁]
      rw [map_prod]
      refine Finset.prod_congr rfl fun P' _ ↦ ?_
      simp [Polynomial.coeToPowerSeries.ringHom_apply]
    have hQ₂_ps : Polynomial.coeToPowerSeries.ringHom Q₂ =
        (1 - PowerSeries.X) * ∏ 𝔭 ∈ SF,
          (1 - PowerSeries.C (ψ.character.toMultiplicativeIdealWeight 𝔭) *
            PowerSeries.X ^ 𝔭.inertiaDeg (𝓞 ℚ)) := by
      dsimp only [Q₂]
      rw [map_mul, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        map_prod]
      congr 1
      refine Finset.prod_congr rfl fun 𝔭 _ ↦ ?_
      simp [Polynomial.coeToPowerSeries.ringHom_apply]
    rw [hQ₁_ps, hQ₂_ps] at hPS
    let invS₁ : PowerSeries ℂ := ∏ P' ∈ S₁, invFactor 1 (P'.inertiaDeg (𝓞 ℚ))
    let invSF : PowerSeries ℂ :=
      ∏ 𝔭 ∈ SF, invFactor (ψ.character.toMultiplicativeIdealWeight 𝔭) (𝔭.inertiaDeg (𝓞 ℚ))
    have hprod₁ : (∏ P' ∈ S₁, (1 - PowerSeries.X ^ P'.inertiaDeg (𝓞 ℚ))) * invS₁ = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun P' hP' ↦ ?_
      have hP'p : P'.IsPrime :=
        ((IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 K₁)).mp hP').1
      have hpos : 0 < P'.inertiaDeg (𝓞 ℚ) := Ideal.inertiaDeg_pos P' (𝓞 ℚ)
      simpa using one_sub_mul_invFactor 1 hpos
    have hprod₂ :
        ((1 - PowerSeries.X) * ∏ 𝔭 ∈ SF,
          (1 - PowerSeries.C (ψ.character.toMultiplicativeIdealWeight 𝔭) *
            PowerSeries.X ^ 𝔭.inertiaDeg (𝓞 ℚ))) * (invFactor 1 1 * invSF) = 1 := by
      rw [mul_mul_mul_comm]
      have ha : (1 - PowerSeries.X) * invFactor 1 1 = 1 := by
        simpa using one_sub_mul_invFactor 1 one_pos
      have hb : (∏ 𝔭 ∈ SF,
          (1 - PowerSeries.C (ψ.character.toMultiplicativeIdealWeight 𝔭) *
            PowerSeries.X ^ 𝔭.inertiaDeg (𝓞 ℚ))) * invSF = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun 𝔭 h𝔭 ↦ ?_
        have h𝔭p : 𝔭.IsPrime :=
          ((IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 F)).mp h𝔭).1
        have hpos : 0 < 𝔭.inertiaDeg (𝓞 ℚ) := Ideal.inertiaDeg_pos 𝔭 (𝓞 ℚ)
        exact one_sub_mul_invFactor _ hpos
      rw [ha, hb, one_mul]
    have hinv_eq : invS₁ = invFactor 1 1 * invSF := by
      calc invS₁ = 1 * invS₁ := (one_mul _).symm
        _ = ((1 - PowerSeries.X) * ∏ 𝔭 ∈ SF,
              (1 - PowerSeries.C (ψ.character.toMultiplicativeIdealWeight 𝔭) *
                PowerSeries.X ^ 𝔭.inertiaDeg (𝓞 ℚ))) *
              (invFactor 1 1 * invSF) * invS₁ := by rw [hprod₂]
        _ = (∏ P' ∈ S₁, (1 - PowerSeries.X ^ P'.inertiaDeg (𝓞 ℚ))) *
              (invFactor 1 1 * invSF) * invS₁ := by rw [← hPS]
        _ = ((∏ P' ∈ S₁, (1 - PowerSeries.X ^ P'.inertiaDeg (𝓞 ℚ))) * invS₁) *
              (invFactor 1 1 * invSF) := by ring
        _ = invFactor 1 1 * invSF := by rw [hprod₁, one_mul]
    have hAF := congrArg (ArithmeticFunction.ofPowerSeries p) hinv_eq
    rw [map_mul] at hAF
    let T₁ : Finset (HeightOneSpectrum (𝓞 K₁)) := S₁.attach.map
      ⟨fun ⟨P', hP'⟩ ↦ by
        have hmem := (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 K₁)).mp hP'
        have : P'.LiesOver v₀.asIdeal := hmem.2
        exact ⟨P', hmem.1, Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot P'⟩,
      fun a b hab ↦ Subtype.ext (congrArg HeightOneSpectrum.asIdeal hab)⟩
    let TF : Finset (HeightOneSpectrum (𝓞 F)) := SF.attach.map
      ⟨fun ⟨𝔭, h𝔭⟩ ↦ by
        have hmem := (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 F)).mp h𝔭
        have : 𝔭.LiesOver v₀.asIdeal := hmem.2
        exact ⟨𝔭, hmem.1, Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot 𝔭⟩,
      fun a b hab ↦ Subtype.ext (congrArg HeightOneSpectrum.asIdeal hab)⟩
    have hS₁_AF : ArithmeticFunction.ofPowerSeries p invS₁ =
        ∏ P' ∈ T₁, wK₁.localArithmeticFactor P' := by
      dsimp only [invS₁]
      rw [map_prod, Finset.prod_map]
      refine (Finset.prod_attach S₁ (fun P' ↦
        ArithmeticFunction.ofPowerSeries p (invFactor 1 (P'.inertiaDeg (𝓞 ℚ))))).symm.trans ?_
      refine Finset.prod_congr rfl fun ⟨P', hP'⟩ _ ↦ ?_
      have hmem := (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 K₁)).mp hP'
      have hP'p : P'.IsPrime := hmem.1
      have hP'l : P'.LiesOver v₀.asIdeal := hmem.2
      let P'v : HeightOneSpectrum (𝓞 K₁) :=
        ⟨P', hP'p, Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot P'⟩
      have hnorm : Ideal.absNorm P'v.asIdeal = p ^ P'v.asIdeal.inertiaDeg (𝓞 ℚ) := by
        change Ideal.absNorm P' = p ^ P'.inertiaDeg (𝓞 ℚ)
        rw [← Ideal.absNorm_pow_inertiaDeg v₀.asIdeal P', hv₀]
      have hw1 : wK₁ ⟨P'v.asIdeal, mem_nonZeroDivisors_of_ne_zero P'v.ne_bot⟩ = 1 := rfl
      have hres := ofPowerSeries_invFactor_eq_localArithmeticFactor wK₁
        (fun _ _ ↦ by simp [wK₁]) hp P'v hnorm
      rw [hw1] at hres
      exact hres
    have hSF_AF : ArithmeticFunction.ofPowerSeries p invSF =
        ∏ 𝔭 ∈ TF, wF.localArithmeticFactor 𝔭 := by
      dsimp only [invSF]
      rw [map_prod, Finset.prod_map]
      refine (Finset.prod_attach SF (fun 𝔭 ↦
        ArithmeticFunction.ofPowerSeries p
          (invFactor (ψ.character.toMultiplicativeIdealWeight 𝔭)
            (𝔭.inertiaDeg (𝓞 ℚ))))).symm.trans ?_
      refine Finset.prod_congr rfl fun ⟨𝔭, h𝔭⟩ _ ↦ ?_
      have hmem := (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 F)).mp h𝔭
      have h𝔭p : 𝔭.IsPrime := hmem.1
      have h𝔭l : 𝔭.LiesOver v₀.asIdeal := hmem.2
      let 𝔭v : HeightOneSpectrum (𝓞 F) :=
        ⟨𝔭, h𝔭p, Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot 𝔭⟩
      have hnorm : Ideal.absNorm 𝔭v.asIdeal = p ^ 𝔭v.asIdeal.inertiaDeg (𝓞 ℚ) := by
        change Ideal.absNorm 𝔭 = p ^ 𝔭.inertiaDeg (𝓞 ℚ)
        rw [← Ideal.absNorm_pow_inertiaDeg v₀.asIdeal 𝔭, hv₀]
      have hw_val : wF ⟨𝔭v.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭v.ne_bot⟩ =
          ψ.character.toMultiplicativeIdealWeight 𝔭 := by
        simp [wF, 𝔭v, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply,
          TauCeti.GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
      rw [← hw_val]
      exact ofPowerSeries_invFactor_eq_localArithmeticFactor wF
        (unitaryIdealWeight_primeIdealPow ψ.character) hp 𝔭v hnorm
    rw [hS₁_AF, hSF_AF] at hAF
    have hT₁_cover : ∀ P' : HeightOneSpectrum (𝓞 K₁), (p : 𝓞 K₁) ∈ P'.asIdeal → P' ∈ T₁ := by
      intro P' hP'
      have hmemS₁ : P'.asIdeal ∈ S₁ :=
        (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 K₁)).mpr
          ⟨P'.isPrime, ⟨(under_eq_of_natCast_mem hp v₀ hv₀ P' hP').symm⟩⟩
      exact Finset.mem_map.mpr ⟨⟨P'.asIdeal, hmemS₁⟩, Finset.mem_attach _ _,
        HeightOneSpectrum.ext rfl⟩
    have hTF_cover : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ 𝔭.asIdeal → 𝔭 ∈ TF := by
      intro 𝔭 h𝔭
      have hmemSF : 𝔭.asIdeal ∈ SF :=
        (IsDedekindDomain.mem_primesOverFinset_iff v₀.ne_bot (𝓞 F)).mpr
          ⟨𝔭.isPrime, ⟨(under_eq_of_natCast_mem hp v₀ hv₀ 𝔭 h𝔭).symm⟩⟩
      exact Finset.mem_map.mpr ⟨⟨𝔭.asIdeal, hmemSF⟩, Finset.mem_attach _ _,
        HeightOneSpectrum.ext rfl⟩
    have hlhs_eval : lhsFn (p ^ k) = (∏ P' ∈ T₁, wK₁.localArithmeticFactor P') (p ^ k) :=
      TauCeti.IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
        TauCeti.IdealArithmeticFunction.isMultiplicative_one hp T₁ hT₁_cover k
    have hrhs_eval : rhsFn (p ^ k) =
        (ArithmeticFunction.ofPowerSeries p (invFactor 1 1) *
          ∏ 𝔭 ∈ TF, wF.localArithmeticFactor 𝔭) (p ^ k) := by
      rw [ArithmeticFunction.coe_mul_zeta_apply, mul_comm, ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun d e ↦
          (∏ 𝔭 ∈ TF, wF.localArithmeticFactor 𝔭) d *
            ArithmeticFunction.ofPowerSeries p (invFactor 1 1) e)]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hd).1
      have hd_pow : (p ^ k / p ^ i) = p ^ (k - i) := Nat.pow_div hi hp.pos
      have h1 : ArithmeticFunction.ofPowerSeries p (invFactor 1 1) (p ^ (k - i)) = 1 :=
        ofPowerSeries_invFactor_one_apply_pow hp (k - i)
      rw [hd_pow, h1, mul_one]
      exact TauCeti.IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
        hwF_mult hp TF hTF_cover i
    rw [hlhs_eval, hrhs_eval, hAF]
  have hne0 : n ≠ 0 := by omega
  have hval := congrArg (fun f : ArithmeticFunction ℂ ↦ f n) heq_fn
  simp only [lhsFn, rhsFn, wK₁, TauCeti.normCoeff_one_apply, hne0, ↓reduceIte] at hval
  rw [ArithmeticFunction.coe_mul_zeta_apply] at hval
  exact hval

/-- Bundled ray-class, integrality, conjugate-conductor, and self-duality hypotheses for the
primitive cubic Artin character `ψ` of `F = L^{A₃}` in an `S₃` Galois closure `L / ℚ` with
imaginary quadratic subfield `F`. -/
theorem cubic_artin_character_rayClass_props
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (eG : (L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin 3))
    (A₃ H : Subgroup (L ≃ₐ[ℚ] L))
    (hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6)
    (hcardA₃ : Nat.card A₃ = 3)
    (hcardH : Nat.card H = 2)
    (hA₃_mem : ∀ g : L ≃ₐ[ℚ] L, g ∈ A₃ ↔ Equiv.Perm.sign (eG g) = 1)
    (hA₃_norm : A₃.Normal)
    [IsAbelianGalois (IntermediateField.fixedField A₃) L]
    (hnR : NumberField.InfinitePlace.nrRealPlaces (IntermediateField.fixedField A₃) = 0)
    (ψ₀ : (L ≃ₐ[IntermediateField.fixedField A₃] L) →* ℂˣ)
    (hψ₀_inj : Function.Injective ψ₀) (hψ₀_cube : ψ₀ ^ 3 = 1) :
    let F := IntermediateField.fixedField A₃
    let ψ := TauCeti.ClassFieldTheory.primitiveArtinCharacter F L ψ₀
    ψ.character ^ 2 ≠ 1 ∧
    (∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      TauCeti.LFunctions.finiteMulChar ψ.character
        (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F)) = 1) ∧
    (∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm ψ.conductor.finitePart →
      ∀ P : HeightOneSpectrum (𝓞 F),
        TauCeti.rationalPrimeBelow P = p → P.asIdeal ∣ ψ.conductor.finitePart) ∧
    (∀ n : ℕ,
      TauCeti.normCoeff F ψ⁻¹.character.toUnitaryIdealWeight.toIdealArithmeticFunction n =
        TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n) := by
  classical
  intro F ψ
  have hLF_deg : Module.finrank F L = 3 := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcardA₃]
  have hcard_GF : Nat.card (L ≃ₐ[F] L) = 3 := by
    rw [IsGalois.card_aut_eq_finrank]; exact hLF_deg
  have hψ₀_ne1 : ψ₀ ≠ 1 := by
    intro h1
    have htriv : ∀ g : L ≃ₐ[F] L, g = 1 := fun g ↦ hψ₀_inj (by rw [h1]; simp)
    have hbot : (⊤ : Subgroup (L ≃ₐ[F] L)) = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      exact fun g _ ↦ htriv g
    have : Nat.card (L ≃ₐ[F] L) = 1 := by rw [← Subgroup.card_top, hbot, Subgroup.card_bot]
    omega
  obtain ⟨hψ_ne1, hψ3, hψ_inf, _⟩ :=
    primitiveArtinCharacter_cubic_props F L hnR hψ₀_inj hψ₀_ne1 hψ₀_cube
  have hψ2 : ψ.character ^ 2 ≠ 1 := by
    intro h2
    have hc1 : ψ.character = 1 := by
      have hpow : ψ.character ^ 3 = ψ.character ^ 2 * ψ.character := pow_succ _ 2
      rw [hψ3, h2] at hpow
      apply MonoidHom.ext; intro c
      have hc := congrArg (fun φ : TauCeti.GlobalNumberFields.RayClassCharacter _ ↦ φ c) hpow
      simpa using hc.symm
    exact hψ_ne1 ((TauCeti.LFunctions.PrimitiveRayClassCharacter.character_eq_one_iff).mp hc1)
  have h_not_dvd_prime : ∀ p : ℕ, p.Prime → ¬ p ∣ Ideal.absNorm ψ.conductor.finitePart →
      TauCeti.LFunctions.finiteMulChar ψ.character
        (Ideal.Quotient.mk ψ.conductor.finitePart (p : 𝓞 F)) = 1 := by
    intro p hp hpndvd
    obtain ⟨v₀, hv₀⟩ := ratPrime_spectrum_of_natPrime p hp
    have hdich := (local_eulerFactor_and_ramification_at_ratPrime eG A₃ H hcardG hcardA₃ hcardH
      hA₃_mem hA₃_norm ψ₀ hψ₀_inj hψ₀_cube v₀).2
    have hspan1 : ψ.character.toMultiplicativeIdealWeight
        (Ideal.span {((p : ℕ) : 𝓞 F)}) = 1 := by
      rcases hdich with ⟨_, hsp⟩ | hall
      · rwa [hv₀] at hsp
      · exfalso
        obtain ⟨Pmax, hPmax, hPu⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 F)
          v₀.asIdeal fun x hx ↦ by
            rw [RingHom.mem_ker] at hx
            rw [(FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 F)) (hx.trans (map_zero _).symm)]
            exact Submodule.zero_mem _
        have hPl : Pmax.LiesOver v₀.asIdeal := ⟨hPu.symm⟩
        have : Pmax.IsPrime := hPmax.isPrime
        let P : HeightOneSpectrum (𝓞 F) :=
          ⟨Pmax, hPmax.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot Pmax⟩
        have hPv : P.under (𝓞 ℚ) = v₀ := HeightOneSpectrum.under_eq_iff_liesOver.mpr hPl
        have hPdvd : P.asIdeal ∣ ψ.conductor.finitePart := hall P hPv
        have hnorm_dvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hPdvd)
        have hPnorm : Ideal.absNorm P.asIdeal = p ^ P.asIdeal.inertiaDeg (𝓞 ℚ) := by
          change Ideal.absNorm Pmax = p ^ Pmax.inertiaDeg (𝓞 ℚ)
          rw [← Ideal.absNorm_pow_inertiaDeg v₀.asIdeal Pmax, hv₀]
        have hfpos : 0 < P.asIdeal.inertiaDeg (𝓞 ℚ) :=
          Ideal.inertiaDeg_pos P.asIdeal (𝓞 ℚ)
        have hp_dvd_P : p ∣ Ideal.absNorm P.asIdeal := by
          rw [hPnorm]
          exact dvd_pow_self p hfpos.ne'
        exact hpndvd (dvd_trans hp_dvd_P hnorm_dvd)
    have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hsp := TauCeti.LFunctions.toMultiplicativeIdealWeight_span_singleton ψ.character hp0
    have hs1 : TauCeti.LFunctions.infiniteSignChar ψ.character
        (TauCeti.GlobalNumberFields.modulusSignHom ψ.conductor
          (Units.mk0 ((p : 𝓞 F) : F) (RingOfIntegers.coe_ne_zero_iff.mpr hp0))) = 1 := by
      have harg : TauCeti.GlobalNumberFields.modulusSignHom ψ.conductor
          (Units.mk0 ((p : 𝓞 F) : F) (RingOfIntegers.coe_ne_zero_iff.mpr hp0)) = 1 :=
        funext fun w ↦ absurd (hψ_inf ▸ w.2) (Finset.notMem_empty w.1)
      rw [harg, map_one]
    rw [hspan1, hs1, Units.val_one, mul_one] at hsp
    exact hsp.symm
  have hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      TauCeti.LFunctions.finiteMulChar ψ.character
        (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F)) = 1 := by
    let N : ℕ := Ideal.absNorm ψ.conductor.finitePart
    have hNpos : 0 < N :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot)
    have hnat : ∀ m : ℕ, 1 ≤ m → Nat.Coprime m N →
        TauCeti.LFunctions.finiteMulChar ψ.character
          (Ideal.Quotient.mk ψ.conductor.finitePart (m : 𝓞 F)) = 1 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm1 hm_cop
        by_cases hN1 : N = 1
        · have htop : ψ.conductor.finitePart = ⊤ :=
            Ideal.absNorm_eq_one_iff.mp hN1
          have hmk : Ideal.Quotient.mk ψ.conductor.finitePart (m : 𝓞 F) = 1 :=
            Ideal.Quotient.eq.mpr (by rw [htop]; exact Submodule.mem_top)
          rw [hmk, map_one]
        · by_cases hm_eq1 : m = 1
          · subst hm_eq1; simp
          · have hm_gt1 : 1 < m := by omega
            let q := m.minFac
            have hq_prime : q.Prime := Nat.minFac_prime hm_gt1.ne'
            have hq_dvd : q ∣ m := Nat.minFac_dvd m
            have hq_ndvd_N : ¬ q ∣ N := by
              intro hqN
              have hq1 : q ∣ Nat.gcd m N := Nat.dvd_gcd hq_dvd hqN
              rw [hm_cop] at hq1
              exact hq_prime.ne_one (Nat.dvd_one.mp hq1)
            let r := m / q
            have hr_mul : q * r = m := Nat.mul_div_cancel' hq_dvd
            have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
            have hr_lt : r < m := Nat.div_lt_self (by omega) hq_prime.one_lt
            have hr_cop : Nat.Coprime r N :=
              hm_cop.coprime_dvd_left ⟨q, by rw [mul_comm, hr_mul]⟩
            have hm_cast : (m : 𝓞 F) = (q : 𝓞 F) * (r : 𝓞 F) := by
              exact_mod_cast hr_mul.symm
            rw [hm_cast, map_mul, map_mul, h_not_dvd_prime q hq_prime hq_ndvd_N,
              ih r hr_lt hr_pos hr_cop, one_mul]
    intro d hd_cop
    let k : ℕ := d.natAbs + 1
    let mZ : ℤ := d + (k : ℤ) * (N : ℤ)
    have hmZ_pos : 0 < mZ := by
      dsimp only [mZ, k]
      have hd_ge : -|d| ≤ d := neg_abs_le d
      have hN_ge : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hNpos
      have hmul : 0 ≤ (|d| + 1) * ((N : ℤ) - 1) :=
        mul_nonneg (by linarith [abs_nonneg d]) (sub_nonneg.mpr hN_ge)
      push_cast
      linarith
    let m : ℕ := mZ.toNat
    have hm_cast : (m : ℤ) = mZ := Int.toNat_of_nonneg hmZ_pos.le
    have hm1 : 1 ≤ m := by omega
    have hm_copZ : IsCoprime (m : ℤ) (N : ℤ) := by
      rw [hm_cast]
      obtain ⟨a, b, hab⟩ := hd_cop
      exact ⟨a, b - a * k, by dsimp [mZ]; linear_combination hab⟩
    have hm_cop : Nat.Coprime m N := Int.isCoprime_iff_nat_coprime.mp hm_copZ
    have hmk_eq : Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F) =
        Ideal.Quotient.mk ψ.conductor.finitePart (m : 𝓞 F) := by
      rw [Ideal.Quotient.eq]
      have hsub : (d : 𝓞 F) - (m : 𝓞 F) = -((k : ℤ) : 𝓞 F) * ((N : ℕ) : 𝓞 F) := by
        have hm_ring : ((m : ℕ) : 𝓞 F) = ((m : ℤ) : 𝓞 F) := by norm_cast
        rw [hm_ring, hm_cast]
        push_cast [mZ]
        ring
      rw [hsub]
      exact Ideal.mul_mem_left _ _ (Ideal.absNorm_mem ψ.conductor.finitePart)
    rw [hmk_eq]
    exact hnat m hm1 hm_cop
  have hψ_conj_cond : ∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm ψ.conductor.finitePart →
      ∀ P : HeightOneSpectrum (𝓞 F),
        TauCeti.rationalPrimeBelow P = p → P.asIdeal ∣ ψ.conductor.finitePart := by
    intro p hp hpdvd P hP_below
    obtain ⟨v₀, hv₀⟩ := ratPrime_spectrum_of_natPrime p hp
    have hP_mem_p : (p : 𝓞 F) ∈ P.asIdeal := by
      have hZ_norm : Ideal.absNorm (P.asIdeal.under ℤ) = p := by
        rwa [← TauCeti.rationalPrimeBelow_def P]
      have hmemZ : (p : ℤ) ∈ P.asIdeal.under ℤ := hZ_norm ▸ Ideal.absNorm_mem (P.asIdeal.under ℤ)
      have hmem' : (algebraMap ℤ (𝓞 F)) (p : ℤ) ∈ P.asIdeal := Ideal.mem_comap.mp hmemZ
      simpa using hmem'
    have hPv : P.under (𝓞 ℚ) = v₀ :=
      HeightOneSpectrum.ext (under_eq_of_natCast_mem hp v₀ hv₀ P hP_mem_p)
    have hdich := (local_eulerFactor_and_ramification_at_ratPrime eG A₃ H hcardG hcardA₃ hcardH
      hA₃_mem hA₃_norm ψ₀ hψ₀_inj hψ₀_cube v₀).2
    rcases hdich with ⟨hnot_supp, _⟩ | hall
    · exfalso
      let s := UniqueFactorizationMonoid.normalizedFactors ψ.conductor.finitePart
      have hprod : s.prod = ψ.conductor.finitePart :=
        Ideal.prod_normalizedFactors_eq_self ψ.conductor.finitePart_ne_bot
      have hnorm_prod : Ideal.absNorm ψ.conductor.finitePart = (s.map Ideal.absNorm).prod := by
        rw [← hprod, map_multiset_prod]
      rw [hnorm_prod] at hpdvd
      have key : ∀ t : Multiset (Ideal (𝓞 F)), p ∣ (t.map Ideal.absNorm).prod →
          ∃ q ∈ t, p ∣ Ideal.absNorm q := fun t ht ↦ by
        induction t using Multiset.induction_on with
        | empty =>
          simp only [Multiset.map_zero, Multiset.prod_zero] at ht
          exact absurd ht hp.not_dvd_one
        | cons a u ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons] at ht
          rcases hp.dvd_mul.mp ht with ha | hu
          · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
          · obtain ⟨q, hq, hqd⟩ := ih hu
            exact ⟨q, Multiset.mem_cons_of_mem hq, hqd⟩
      obtain ⟨q, hqs, hq_dvd⟩ := key s hpdvd
      have hq_prime : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hqs
      have hq_isPrime : q.IsPrime := Ideal.isPrime_of_prime hq_prime
      have hq0 : q ≠ ⊥ := hq_prime.ne_zero
      let Qv : HeightOneSpectrum (𝓞 F) := ⟨q, hq_isPrime, hq0⟩
      let vQ : HeightOneSpectrum (𝓞 ℚ) := Qv.under (𝓞 ℚ)
      have : q.IsPrime := hq_isPrime
      have : q.LiesOver vQ.asIdeal := ⟨rfl⟩
      have hq_norm : Ideal.absNorm q = Ideal.absNorm vQ.asIdeal ^ q.inertiaDeg (𝓞 ℚ) := by
        rw [← Ideal.absNorm_pow_inertiaDeg vQ.asIdeal q]
      have hvQ_prime : (Ideal.absNorm vQ.asIdeal).Prime := (ratPrime_absNorm_eq vQ).2
      have hp_dvd_vQ : p ∣ Ideal.absNorm vQ.asIdeal := by
        rw [hq_norm] at hq_dvd
        exact hp.dvd_of_dvd_pow hq_dvd
      have hp_eq_vQ : p = Ideal.absNorm vQ.asIdeal :=
        (hvQ_prime.eq_one_or_self_of_dvd p hp_dvd_vQ).resolve_left hp.ne_one
      have hp_mem_q : (p : 𝓞 F) ∈ q := by
        have hvQ_mem : (p : 𝓞 ℚ) ∈ vQ.asIdeal := hp_eq_vQ ▸ Ideal.absNorm_mem vQ.asIdeal
        change (p : 𝓞 ℚ) ∈ q.under (𝓞 ℚ) at hvQ_mem
        simpa using hvQ_mem
      have hQv : Qv.under (𝓞 ℚ) = v₀ :=
        HeightOneSpectrum.ext (under_eq_of_natCast_mem hp v₀ hv₀ Qv hp_mem_q)
      have hqdvd_cond : q ∣ ψ.conductor.finitePart :=
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hqs
      have hQv_supp : Qv ∈ ψ.conductor.support := by
        rw [TauCeti.GlobalNumberFields.Modulus.mem_support_iff]
        exact hqdvd_cond
      exact hnot_supp Qv hQv hQv_supp
    · exact hall P hPv
  have hnorm_int : ∀ n : ℕ, 1 ≤ n →
      ∃ c : ℤ, TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n =
        c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn1
      have hsum := dedekindZetaCoeff_eq_sum_divisors_normCoeff_cubic eG A₃ H hcardG hcardA₃ hcardH
        hA₃_mem hA₃_norm ψ₀ hψ₀_inj hψ₀_cube hn1
      have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
      have hsplit : ∑ d ∈ n.divisors,
          TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction d =
          TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n +
            ∑ d ∈ n.divisors.erase n,
              TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction d :=
        (Finset.add_sum_erase n.divisors _ hn_mem).symm
      dsimp only at hsum
      rw [hsplit] at hsum
      have hex_erase : ∀ d ∈ n.divisors.erase n, ∃ c : ℤ,
          TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction d = c := by
        intro d hd
        have hd_mem := Finset.mem_erase.mp hd
        have hd_dvd := (Nat.mem_divisors.mp hd_mem.2).1
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
        have hd_lt : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) hd_mem.1
        exact ih d hd_lt hd_pos
      choose c hc using fun (d : {d : ℕ // d ∈ n.divisors.erase n}) ↦ hex_erase d.1 d.2
      let s_int : ℤ := ∑ d ∈ (n.divisors.erase n).attach, c d
      refine ⟨(TauCeti.dedekindZetaCoeff (IntermediateField.fixedField H) n : ℤ) - s_int, ?_⟩
      have hs_eq : ∑ d ∈ n.divisors.erase n,
          TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction d =
          (s_int : ℂ) := by
        dsimp only [s_int]
        rw [← Finset.sum_attach (n.divisors.erase n)]
        push_cast
        refine Finset.sum_congr rfl fun d _ ↦ hc d
      rw [hs_eq] at hsum
      push_cast
      linear_combination -hsum
  have hstar : ψ⁻¹.character.toUnitaryIdealWeight.toIdealArithmeticFunction =
      star ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction := by
    ext I
    change (ψ⁻¹.character.toUnitaryIdealWeight.toIdealArithmeticFunction I) =
      star (ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction I)
    simp only [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply,
      TauCeti.GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
    rw [TauCeti.LFunctions.PrimitiveRayClassCharacter.character_inv]
    by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 F)) ψ.conductor.support
    · have hI_inv : Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (ψ⁻¹.conductor.support) := by
        rwa [TauCeti.LFunctions.PrimitiveRayClassCharacter.conductor_inv]
      have hw1 : ψ.character.toMultiplicativeIdealWeight (I : Ideal (𝓞 F)) =
          ((ψ.character.onIdeals ⟨(I : Ideal (𝓞 F)),
            TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
              (Ideal.isPrimeTo_iff.mp hI)⟩ : ℂˣ) : ℂ) :=
        TauCeti.GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo
          ψ.character hI
      have hw2 : ψ.character⁻¹.toMultiplicativeIdealWeight (I : Ideal (𝓞 F)) =
          (((ψ.character.onIdeals ⟨(I : Ideal (𝓞 F)),
            TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
              (Ideal.isPrimeTo_iff.mp hI)⟩)⁻¹ : ℂˣ) : ℂ) := by
        open TauCeti.GlobalNumberFields (RayClassCharacter) in
        have h' := RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo
          (ψ.character⁻¹)
            (by simpa [TauCeti.LFunctions.PrimitiveRayClassCharacter.conductor_inv] using hI_inv)
        rw [h', TauCeti.GlobalNumberFields.RayClassCharacter.onIdeals_apply, MonoidHom.inv_apply,
          TauCeti.GlobalNumberFields.RayClassCharacter.onIdeals_apply]
      have hnorm1 : ‖ψ.character.toMultiplicativeIdealWeight (I : Ideal (𝓞 F))‖ = 1 := by
        rw [← TauCeti.GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
        exact TauCeti.UnitaryIdealWeight.norm_eq_one ψ.character.toUnitaryIdealWeight (by
          rw [TauCeti.GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
          exact (ψ.character.toMultiplicativeIdealWeight.apply_ne_zero_iff_isGood _).mp (by
            rw [hw1]; exact Units.ne_zero _))
      have hz0 : ψ.character.toMultiplicativeIdealWeight (I : Ideal (𝓞 F)) ≠ 0 := by
        rw [hw1]; exact Units.ne_zero _
      have hmul_conj : ψ.character.toMultiplicativeIdealWeight (I : Ideal (𝓞 F)) *
          star (ψ.character.toMultiplicativeIdealWeight (I : Ideal (𝓞 F))) = 1 := by
        rw [Complex.star_def, Complex.mul_conj,
          show Complex.normSq (ψ.character.toMultiplicativeIdealWeight (I : Ideal (𝓞 F))) =
            ‖ψ.character.toMultiplicativeIdealWeight (I : Ideal (𝓞 F))‖ ^ 2 from
              Complex.normSq_eq_norm_sq _, hnorm1]
        simp
      rw [hw2, Units.val_inv_eq_inv_val, ← hw1]
      exact mul_left_cancel₀ hz0 (by rw [mul_inv_cancel₀ hz0, hmul_conj])
    · have hI_inv : ¬ Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (ψ⁻¹.conductor.support) := by
        simpa [TauCeti.LFunctions.PrimitiveRayClassCharacter.conductor_inv] using hI
      open TauCeti.GlobalNumberFields (RayClassCharacter) in
      rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo ψ.character hI,
        RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo (ψ.character⁻¹)
          (by simpa [TauCeti.LFunctions.PrimitiveRayClassCharacter.conductor_inv] using hI_inv),
        star_zero]
  have hψ_dual : ∀ n : ℕ,
      TauCeti.normCoeff F ψ⁻¹.character.toUnitaryIdealWeight.toIdealArithmeticFunction n =
        TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · obtain ⟨c, hc⟩ := hnorm_int n (Nat.pos_of_ne_zero hn0)
      rw [hstar, TauCeti.normCoeff_star_apply, hc]
      simp
  exact ⟨hψ2, hψ_int, hψ_conj_cond, hψ_dual⟩

end MainBridgeTheorems

end PaperLib.NumberField
