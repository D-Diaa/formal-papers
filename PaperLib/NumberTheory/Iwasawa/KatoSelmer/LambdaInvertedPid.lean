/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
public import TauCeti.RingTheory.Iwasawa.Char.Ideal
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant
public import TauCeti.RingTheory.Iwasawa.MuInvariant
public import TauCeti.RingTheory.Iwasawa.StructureTheorem
public import TauCeti.RingTheory.Polynomial.Distinguished
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries
public import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

import Mathlib.Tactic.Ring

/-!
# The Uniformizer-Inverted Iwasawa Algebra and Characteristic Ideal Divisibility

Let `O` be a commutative ring with a distinguished element `ϖ` (typically a complete discrete
valuation ring with uniformizer `ϖ`, such as `ℤ_[p]` with `ϖ = p`), and let `Λ = O⟦X⟧` be the
one-variable Iwasawa power series algebra. In K. Kato's proof of the cyclotomic Iwasawa main
conjecture one-sided divisibility and finite-level Bloch--Kato Selmer vanishing without residual
Galois irreducibility (Kato 2004, *Astérisque* 295, §14, Theorem 14.2(2); compare Washington
1997, *Introduction to Cyclotomic Fields*, Chapter 13), vertical `ϖ`-power torsion (`μ > 0`) in
Euler-system and Coleman/Perrin-Riou quotients obstructs integral characteristic-ideal divisibility
in `O⟦X⟧`, but vanishes identically after inverting `ϖ`.

This module constructs the uniformizer-inverted Iwasawa algebra
`LambdaInverted O ϖ := Localization.Away (PowerSeries.C ϖ : PowerSeries O)` (representing
`Λ ⊗_O Frac(O) = Λ[1/ϖ]`) together with the pushed-forward characteristic ideal
`charIdealInverted O ϖ M`, and develops the complete `Λ[1/ϖ]` principal-ideal divisibility and
cancellation calculus required for Kato's Theorem 14.2(2):

1. **Localization, integral domain, and principal ideal domain structure**:
   `toLambdaInverted O ϖ` sends `C ϖ` (and `C (ϖ ^ n)`) to units, is injective whenever `O` is a
   domain and `ϖ ≠ 0`, and makes `LambdaInverted O ϖ` an integral domain (`lambdaInvPid_isDomain`).
   When `O` is an adically complete discrete valuation ring with uniformizer `ϖ`, Weierstrass
   preparation (`PowerSeries.exists_pow_mul_distinguished_mul_unit`) pulls every ideal of
   `LambdaInverted O ϖ` back to `(FractionRing O)[X]`, proving that `LambdaInverted O ϖ` is a
   principal ideal domain (`lambdaInvPid_isPrincipalIdealRing`) and that a distinguished polynomial
   `F ∈ O[X]` becomes a unit in `LambdaInverted O ϖ` if and only if `F = 1`
   (`lambdaInvPid_isUnit_distinguished_iff_eq_one`).
2. **Elimination of `ϖ ^ μ` and exact multiplicativity**:
   `charIdealInverted O ϖ` is multiplicative in short exact sequences of finitely generated torsion
   `O⟦X⟧`-modules (`charIdealInverted_mul_of_exact`), absorbs the vertical factor `ϖ ^ μ(M)` into
   the unit group so that `charIdealInverted O ϖ M` is generated solely by the image of the
   distinguished characteristic polynomial `TauCeti.Iwasawa.charPoly O M`
   (`charIdealInverted_eq_span_charPoly`), is never `(0)` (`charIdealInverted_ne_bot`), and equals
   `⊤` if and only if `charPoly O M = 1` (equivalently `lambdaInvariant O M = 0`).
3. **Principal ideal order-divisibility equivalence and Poitou--Tate cancellation**:
   For principal ideals in `LambdaInverted O ϖ`, ideal divisibility `A ∣ B` coincides with reverse
   inclusion `B ≤ A` (`lambdaInvPid_dvd_iff_le_of_isPrincipal`, `charIdealInverted_dvd_iff_le`).
   Cancelling nonzero principal characteristic ideals across Kato's four-term Poitou--Tate exact
   sequence and Kolyvagin's Euler-system bound `char(X_str) ∣ char(H¹_Iw / Λ z)` yields both
   `charIdealInverted O ϖ X_f ∣ Ideal.span {toLambdaInverted O ϖ Lp}` and
   `Ideal.span {toLambdaInverted O ϖ Lp} ≤ charIdealInverted O ϖ X_f`
   (`charIdealInverted_dvd_of_mul_cancel`, `charIdealInverted_dvd_of_two_exact`), along with the
   `λ`-invariant bound `lambdaInvariant O X_f ≤ Lp.lambdaInvariant`
   (`charIdealInverted_lambdaInvariant_le_of_dvd_span`).
4. **Unconditional `ℤ_[p]⟦X⟧` non-vacuity producers and vertical `μ > 0` sharpness**:
   Concrete cyclic torsion modules `ℤ_[p]⟦X⟧ ⧸ (X - p)`, `ℤ_[p]⟦X⟧ ⧸ (p(X - p))`, and
   `ℤ_[p]⟦X⟧ ⧸ (p)` demonstrate nontrivial horizontal properness, stripping of vertical `p`-torsion
   in `Λ[1/p]`, and the exact failure of integral divisibility when `μ > 0` and `L_p = 1`
   (`lambdaInvPid_vertical_sharpness`).

## Main declarations

* `NumberTheory.Iwasawa.KatoSelmer.LambdaInverted`,
  `NumberTheory.Iwasawa.KatoSelmer.toLambdaInverted`
* `NumberTheory.Iwasawa.KatoSelmer.lambdaInvPid_isDomain`,
  `NumberTheory.Iwasawa.KatoSelmer.lambdaInvPid_isPrincipalIdealRing`,
  `NumberTheory.Iwasawa.KatoSelmer.lambdaInvPid_isUnit_distinguished_iff_eq_one`
* `NumberTheory.Iwasawa.KatoSelmer.charIdealInverted`,
  `NumberTheory.Iwasawa.KatoSelmer.charIdealInverted_mul_of_exact`,
  `NumberTheory.Iwasawa.KatoSelmer.charIdealInverted_eq_span_charPoly`
* `NumberTheory.Iwasawa.KatoSelmer.charIdealInverted_dvd_of_mul_cancel`,
  `NumberTheory.Iwasawa.KatoSelmer.charIdealInverted_dvd_of_two_exact`,
  `NumberTheory.Iwasawa.KatoSelmer.charIdealInverted_lambdaInvariant_le_of_dvd_span`
* `NumberTheory.Iwasawa.KatoSelmer.lambdaInvPid_charIdealInverted_horizontalMod`,
  `NumberTheory.Iwasawa.KatoSelmer.lambdaInvPid_charIdealInverted_mixedMod`,
  `NumberTheory.Iwasawa.KatoSelmer.lambdaInvPid_vertical_sharpness`
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.KatoSelmer

/-! ### 1. The Uniformizer-Inverted Iwasawa Algebra `Λ[1/ϖ]` -/

/-- The uniformizer-inverted one-variable Iwasawa algebra `Λ[1/ϖ] = (O⟦X⟧)[1/(C ϖ)]`, realized as
`Localization.Away (PowerSeries.C ϖ : PowerSeries O)` (`def:lambda-inverted-algebra`). -/
abbrev LambdaInverted (O : Type*) [CommRing O] (ϖ : O) : Type _ :=
  Localization.Away (PowerSeries.C ϖ : PowerSeries O)

/-- The canonical localization ring homomorphism `O⟦X⟧ →+* Λ[1/ϖ]` into `LambdaInverted O ϖ`
(`def:lambda-inverted-algebra`). -/
@[expose] noncomputable def toLambdaInverted (O : Type*) [CommRing O] (ϖ : O) :
    PowerSeries O →+* LambdaInverted O ϖ :=
  algebraMap (PowerSeries O) (LambdaInverted O ϖ)

/-- The canonical map `toLambdaInverted O ϖ` agrees definitionally with `algebraMap`
(`def:lambda-inverted-algebra`). -/
theorem toLambdaInverted_eq_algebraMap (O : Type*) [CommRing O] (ϖ : O) :
    toLambdaInverted O ϖ = algebraMap (PowerSeries O) (LambdaInverted O ϖ) :=
  rfl

/-- Private bridge identifying the coercion `(P : O⟦X⟧)` of a polynomial `P ∈ O[X]` with
`Polynomial.aeval PowerSeries.X P`. -/
private lemma coe_poly_eq_aeval_X {O : Type*} [CommRing O] (P : Polynomial O) :
    (P : PowerSeries O) = Polynomial.aeval (PowerSeries.X : PowerSeries O) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [hp, hq]
  | monomial n a =>
    rw [Polynomial.coe_monomial, Polynomial.aeval_monomial, PowerSeries.monomial_eq_C_mul_X_pow]
    rfl

/-- Private helper showing `Submonoid.powers (C ϖ)` consists of non-zero-divisors in `O⟦X⟧` when
`O` is a domain and `ϖ ≠ 0`. -/
private lemma powers_C_le_nonZeroDivisors {O : Type*} [CommRing O] [IsDomain O] {ϖ : O}
    (hϖ : ϖ ≠ 0) :
    Submonoid.powers (PowerSeries.C ϖ : PowerSeries O) ≤ nonZeroDivisors (PowerSeries O) := by
  rw [Submonoid.powers_le]
  refine mem_nonZeroDivisors_of_ne_zero ?_
  intro hzero
  have hcoeff : PowerSeries.coeff 0 (PowerSeries.C ϖ : PowerSeries O) = 0 := by
    rw [hzero, map_zero]
  rw [PowerSeries.coeff_zero_C] at hcoeff
  exact hϖ hcoeff

/-- The constant power series `C ϖ` maps to a unit in `LambdaInverted O ϖ`
(`prop:lambda-inverted-domain`). -/
theorem lambdaInvPid_isUnit_C {O : Type*} [CommRing O] (ϖ : O) :
    IsUnit (toLambdaInverted O ϖ (PowerSeries.C ϖ)) :=
  IsLocalization.Away.algebraMap_isUnit (PowerSeries.C ϖ : PowerSeries O)

/-- Every uniformizer power `C (ϖ ^ n)` maps to a unit in `LambdaInverted O ϖ`
(`prop:lambda-inverted-domain`). -/
theorem lambdaInvPid_isUnit_C_pow {O : Type*} [CommRing O] (ϖ : O) (n : ℕ) :
    IsUnit (toLambdaInverted O ϖ (PowerSeries.C (ϖ ^ n))) := by
  rw [map_pow, map_pow]
  exact (lambdaInvPid_isUnit_C ϖ).pow n

/-- The principal ideal generated by `toLambdaInverted O ϖ (C ϖ)` in `LambdaInverted O ϖ` is the
unit ideal `⊤` (`prop:lambda-inverted-domain`). -/
@[simp]
theorem lambdaInvPid_span_C_eq_top {O : Type*} [CommRing O] (ϖ : O) :
    Ideal.span {toLambdaInverted O ϖ (PowerSeries.C ϖ)} = ⊤ :=
  Ideal.span_singleton_eq_top.mpr (lambdaInvPid_isUnit_C ϖ)

/-- The principal ideal generated by `toLambdaInverted O ϖ (C (ϖ ^ n))` in `LambdaInverted O ϖ` is
the unit ideal `⊤` (`prop:lambda-inverted-domain`). -/
theorem lambdaInvPid_span_C_pow_eq_top {O : Type*} [CommRing O] (ϖ : O) (n : ℕ) :
    Ideal.span {toLambdaInverted O ϖ (PowerSeries.C (ϖ ^ n))} = ⊤ :=
  Ideal.span_singleton_eq_top.mpr (lambdaInvPid_isUnit_C_pow ϖ n)

/-- When `O` is an integral domain and `ϖ ≠ 0`, the localization map
`toLambdaInverted O ϖ : O⟦X⟧ →+* LambdaInverted O ϖ` is injective
(`prop:lambda-inverted-domain`). -/
theorem lambdaInvPid_toLambdaInverted_injective {O : Type*} [CommRing O] [IsDomain O] {ϖ : O}
    (hϖ : ϖ ≠ 0) :
    Function.Injective (toLambdaInverted O ϖ) :=
  IsLocalization.injective (M := Submonoid.powers (PowerSeries.C ϖ : PowerSeries O))
    (LambdaInverted O ϖ) (powers_C_le_nonZeroDivisors hϖ)

/-- Over a domain `O` with `ϖ ≠ 0`, `toLambdaInverted O ϖ f = 0` holds if and only if `f = 0`
(`prop:lambda-inverted-domain`). -/
theorem lambdaInvPid_toLambdaInverted_eq_zero_iff {O : Type*} [CommRing O] [IsDomain O] {ϖ : O}
    (hϖ : ϖ ≠ 0) {f : PowerSeries O} :
    toLambdaInverted O ϖ f = 0 ↔ f = 0 :=
  map_eq_zero_iff (toLambdaInverted O ϖ) (lambdaInvPid_toLambdaInverted_injective hϖ)

/-- When `O` is an integral domain and `ϖ ≠ 0`, `LambdaInverted O ϖ` is an integral domain
(`prop:lambda-inverted-domain`). -/
theorem lambdaInvPid_isDomain {O : Type*} [CommRing O] [IsDomain O] {ϖ : O} (hϖ : ϖ ≠ 0) :
    IsDomain (LambdaInverted O ϖ) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Submonoid.powers (PowerSeries.C ϖ : PowerSeries O))
    (LambdaInverted O ϖ) (powers_C_le_nonZeroDivisors hϖ)

/-! ### 2. Weierstrass Preparation and Principal Ideal Domain Structure of `Λ[1/ϖ]` -/

/-- Canonical ring homomorphism `FractionRing O →+* LambdaInverted O ϖ` lifting
`O →+* LambdaInverted O ϖ` over a discrete valuation ring `O` with uniformizer `ϖ`
(`thm:lambda-inverted-is-pid`). -/
@[expose] noncomputable def lambdaInvPidFractionLift {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) :
    FractionRing O →+* LambdaInverted O ϖ :=
  IsLocalization.lift (M := nonZeroDivisors O) (g := (toLambdaInverted O ϖ).comp PowerSeries.C)
    (by
      intro y
      have hy0 : (y : O) ≠ 0 := nonZeroDivisors.ne_zero y.2
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hy0 hϖ
      have hpow : IsUnit (((toLambdaInverted O ϖ).comp PowerSeries.C) (ϖ ^ n)) := by
        simp only [RingHom.comp_apply]
        exact lambdaInvPid_isUnit_C_pow ϖ n
      rw [← hu, map_mul] at hpow
      exact isUnit_of_mul_isUnit_left hpow)

/-- Canonical ring homomorphism `(FractionRing O)[X] →+* LambdaInverted O ϖ` extending scalar
inversion `FractionRing O →+* LambdaInverted O ϖ` and sending `X` to `toLambdaInverted O ϖ X`
(`thm:lambda-inverted-is-pid`). -/
@[expose] noncomputable def lambdaInvPidFromFractionPoly {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) :
    Polynomial (FractionRing O) →+* LambdaInverted O ϖ :=
  Polynomial.eval₂RingHom (lambdaInvPidFractionLift hϖ) (toLambdaInverted O ϖ PowerSeries.X)

/-- Private compatibility showing `lambdaInvPidFromFractionPoly` restricts on `O[X]` to
`toLambdaInverted O ϖ` composed with polynomial-to-power-series coercion. -/
private lemma lambdaInvPidFromFractionPoly_map {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (P : Polynomial O) :
    lambdaInvPidFromFractionPoly hϖ (P.map (algebraMap O (FractionRing O))) =
      toLambdaInverted O ϖ (P : PowerSeries O) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, hp, hq, Polynomial.coe_add, map_add]
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow,
      map_mul, map_pow]
    change Polynomial.eval₂ (lambdaInvPidFractionLift hϖ) (toLambdaInverted O ϖ PowerSeries.X)
      ((Polynomial.monomial n) ((algebraMap O (FractionRing O)) a)) = _
    rw [Polynomial.eval₂_monomial, lambdaInvPidFractionLift, IsLocalization.lift_eq,
      RingHom.comp_apply]

/-- Over an adically complete discrete valuation ring `O` with uniformizer `ϖ`, the principal ideal
generated by any nonzero power series `f ∈ O⟦X⟧` in `LambdaInverted O ϖ` coincides with the
principal ideal generated by a distinguished polynomial `P ∈ O[X]`
(`thm:lambda-inverted-is-pid`). -/
theorem lambdaInvPid_span_eq_span_distinguished {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) {f : PowerSeries O} (hf : f ≠ 0) :
    ∃ P : Polynomial O, P.IsDistinguishedAt (IsLocalRing.maximalIdeal O) ∧
      Ideal.span {toLambdaInverted O ϖ f} =
        Ideal.span {toLambdaInverted O ϖ (Polynomial.aeval PowerSeries.X P)} := by
  obtain ⟨m, P, u, -, -, hP, rfl⟩ := PowerSeries.exists_pow_mul_distinguished_mul_unit hϖ hf
  refine ⟨P, hP, ?_⟩
  rw [← coe_poly_eq_aeval_X P, map_mul, map_mul]
  have hunit : IsUnit (toLambdaInverted O ϖ (PowerSeries.C (ϖ ^ m)) *
      toLambdaInverted O ϖ (u : PowerSeries O)) :=
    (lambdaInvPid_isUnit_C_pow ϖ m).mul (u.isUnit.map (toLambdaInverted O ϖ))
  obtain ⟨v, hv⟩ := hunit
  rw [← hv, mul_comm (v : LambdaInverted O ϖ)]
  exact Ideal.span_singleton_mul_right_unit v.isUnit _

/-- **Principal ideal domain theorem for `Λ[1/ϖ]`.** Over an adically complete discrete valuation
ring `O` with uniformizer `ϖ`, every ideal of `LambdaInverted O ϖ` is principal; together with
`lambdaInvPid_isDomain`, `LambdaInverted O ϖ` is a principal ideal domain
(`thm:lambda-inverted-is-pid`). -/
theorem lambdaInvPid_isPrincipalIdealRing {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) :
    IsPrincipalIdealRing (LambdaInverted O ϖ) := by
  refine ⟨fun I ↦ ?_⟩
  let ψ := lambdaInvPidFromFractionPoly hϖ
  have hmap : Ideal.map ψ (Ideal.comap ψ I) = I := by
    refine le_antisymm Ideal.map_comap_le fun z hz ↦ ?_
    obtain ⟨⟨f, s⟩, hfs⟩ :=
      IsLocalization.surj (Submonoid.powers (PowerSeries.C ϖ : PowerSeries O)) z
    obtain ⟨k, hk⟩ := s.2
    have hs_eq : (s : PowerSeries O) = PowerSeries.C ϖ ^ k := hk.symm
    have hunit_s : IsUnit (toLambdaInverted O ϖ (PowerSeries.C ϖ ^ k)) := by
      rw [map_pow]
      exact (lambdaInvPid_isUnit_C ϖ).pow k
    have hfz : toLambdaInverted O ϖ f = z * toLambdaInverted O ϖ (PowerSeries.C ϖ ^ k) := by
      have hfs' : z * toLambdaInverted O ϖ (s : PowerSeries O) = toLambdaInverted O ϖ f := hfs
      rw [hs_eq] at hfs'
      exact hfs'.symm
    have hfI : toLambdaInverted O ϖ f ∈ I := by
      rw [hfz]
      exact I.mul_mem_right _ hz
    rcases eq_or_ne f 0 with rfl | hf0
    · obtain ⟨us, hus⟩ := hunit_s
      have hz0 : z = 0 := by
        have hmul0 : z * (us : LambdaInverted O ϖ) = 0 := by
          rw [hus, ← hfz, map_zero]
        simpa using congrArg (· * (↑us⁻¹ : LambdaInverted O ϖ)) hmul0
      rw [hz0]
      exact Ideal.zero_mem _
    · obtain ⟨m, P, u, -, -, -, rfl⟩ :=
        PowerSeries.exists_pow_mul_distinguished_mul_unit hϖ hf0
      have hunit_mu : IsUnit (toLambdaInverted O ϖ (PowerSeries.C (ϖ ^ m)) *
          toLambdaInverted O ϖ (u : PowerSeries O)) :=
        (lambdaInvPid_isUnit_C_pow ϖ m).mul (u.isUnit.map (toLambdaInverted O ϖ))
      obtain ⟨v, hv⟩ := hunit_mu
      have hPI : toLambdaInverted O ϖ (P : PowerSeries O) ∈ I := by
        have hmulI : (v : LambdaInverted O ϖ) * toLambdaInverted O ϖ (P : PowerSeries O) ∈ I := by
          rw [hv, ← map_mul, ← map_mul]
          exact hfI
        simpa [← mul_assoc] using I.mul_mem_left (↑v⁻¹ : LambdaInverted O ϖ) hmulI
      have hP_mem_map : toLambdaInverted O ϖ (P : PowerSeries O) ∈
          Ideal.map ψ (Ideal.comap ψ I) := by
        rw [← lambdaInvPidFromFractionPoly_map hϖ P]
        apply Ideal.mem_map_of_mem ψ
        rw [Ideal.mem_comap, lambdaInvPidFromFractionPoly_map hϖ P]
        exact hPI
      obtain ⟨us, hus⟩ := hunit_s
      have hz_eq : z = (↑us⁻¹ : LambdaInverted O ϖ) * (v : LambdaInverted O ϖ) *
          toLambdaInverted O ϖ (P : PowerSeries O) := by
        have h1 : z * (us : LambdaInverted O ϖ) =
            (v : LambdaInverted O ϖ) * toLambdaInverted O ϖ (P : PowerSeries O) := by
          rw [hus, ← hfz, map_mul, map_mul, hv]
        calc
          z = z * (us : LambdaInverted O ϖ) * (↑us⁻¹ : LambdaInverted O ϖ) := by simp
          _ = (v : LambdaInverted O ϖ) * toLambdaInverted O ϖ (P : PowerSeries O) *
              (↑us⁻¹ : LambdaInverted O ϖ) := by rw [h1]
          _ = (↑us⁻¹ : LambdaInverted O ϖ) * (v : LambdaInverted O ϖ) *
              toLambdaInverted O ϖ (P : PowerSeries O) := by ring
      rw [hz_eq]
      exact (Ideal.map ψ (Ideal.comap ψ I)).mul_mem_left _ hP_mem_map
  obtain ⟨g, hg⟩ :=
    (inferInstance : IsPrincipalIdealRing (Polynomial (FractionRing O))).principal (Ideal.comap ψ I)
  refine ⟨ψ g, ?_⟩
  rw [← hmap, hg, Ideal.map_span, Set.image_singleton]

/-- A polynomial `F ∈ O[X]` distinguished at the maximal ideal of an adically complete discrete
valuation ring `O` becomes a unit in `LambdaInverted O ϖ` if and only if `F = 1`
(`thm:lambda-inverted-is-pid`). -/
theorem lambdaInvPid_isUnit_distinguished_iff_eq_one {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) {F : Polynomial O}
    (hF : F.IsDistinguishedAt (IsLocalRing.maximalIdeal O)) :
    IsUnit (toLambdaInverted O ϖ (Polynomial.aeval PowerSeries.X F)) ↔ F = 1 := by
  refine ⟨fun hunit ↦ ?_, fun h1 ↦ ?_⟩
  · rw [← coe_poly_eq_aeval_X F] at hunit
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hunit
    obtain ⟨⟨g, s⟩, hgs⟩ :=
      IsLocalization.surj (Submonoid.powers (PowerSeries.C ϖ : PowerSeries O)) z
    obtain ⟨k, hk⟩ := s.2
    have hs_eq : (s : PowerSeries O) = PowerSeries.C ϖ ^ k := hk.symm
    have hinj := lambdaInvPid_toLambdaInverted_injective hϖ.ne_zero
    have hfg_loc : toLambdaInverted O ϖ (g * (F : PowerSeries O)) =
        toLambdaInverted O ϖ (PowerSeries.C (ϖ ^ k)) := by
      rw [map_mul, map_pow]
      calc
        toLambdaInverted O ϖ g * toLambdaInverted O ϖ (F : PowerSeries O)
          = z * toLambdaInverted O ϖ (PowerSeries.C ϖ ^ k) *
              toLambdaInverted O ϖ (F : PowerSeries O) := by
            have hgs' : z * toLambdaInverted O ϖ (s : PowerSeries O) =
                toLambdaInverted O ϖ g := hgs
            rw [hs_eq] at hgs'
            rw [hgs']
        _ = (toLambdaInverted O ϖ (F : PowerSeries O) * z) *
              toLambdaInverted O ϖ (PowerSeries.C ϖ ^ k) := by ring
        _ = 1 * toLambdaInverted O ϖ (PowerSeries.C ϖ ^ k) := by rw [hz]
        _ = toLambdaInverted O ϖ (PowerSeries.C ϖ ^ k) := by rw [one_mul]
    have hfg : g * (F : PowerSeries O) = PowerSeries.C (ϖ ^ k) := hinj hfg_loc
    have hCk_ne : (PowerSeries.C (ϖ ^ k) : PowerSeries O) ≠ 0 := by
      intro h0
      have hc : PowerSeries.coeff 0 (PowerSeries.C (ϖ ^ k) : PowerSeries O) = 0 := by
        rw [h0, map_zero]
      rw [PowerSeries.coeff_zero_C] at hc
      exact pow_ne_zero k hϖ.ne_zero hc
    have hg0 : g ≠ 0 := left_ne_zero_of_mul (hfg ▸ hCk_ne)
    obtain ⟨m, P, u, -, -, hP, rfl⟩ := PowerSeries.exists_pow_mul_distinguished_mul_unit hϖ hg0
    have hweier :
        PowerSeries.C (ϖ ^ m) * (u : PowerSeries O) * ((P * F : Polynomial O) : PowerSeries O) =
          PowerSeries.C (ϖ ^ k) * ((1 : (PowerSeries O)ˣ) : PowerSeries O) *
            ((1 : Polynomial O) : PowerSeries O) := by
      rw [Polynomial.coe_mul, ← mul_assoc, hfg, Units.val_one, Polynomial.coe_one, mul_one, mul_one]
    have hPF : P * F = 1 :=
      ((PowerSeries.C_pow_mul_unit_mul_inj hϖ (hP.mul hF) Polynomial.isDistinguishedAt_one).mp
        hweier).2.2
    have hdeg0 : F.natDegree = 0 := by
      have hdeg_mul := hP.monic.natDegree_mul hF.monic
      rw [hPF, Polynomial.natDegree_one] at hdeg_mul
      omega
    exact Polynomial.eq_one_of_monic_natDegree_zero hF.monic hdeg0
  · rw [h1, map_one, map_one]
    exact isUnit_one

/-! ### 3. Pushed-Forward Characteristic Ideals and Uniformizer Absorption -/

/-- The characteristic ideal of an `O⟦X⟧`-module `M` pushed forward along `toLambdaInverted O ϖ` to
the uniformizer-inverted Iwasawa algebra `LambdaInverted O ϖ` (`def:char-ideal-inverted`). -/
@[expose] noncomputable def charIdealInverted (O : Type*) [CommRing O] (ϖ : O) (M : Type*)
    [AddCommGroup M] [Module (PowerSeries O) M] : Ideal (LambdaInverted O ϖ) :=
  Ideal.map (toLambdaInverted O ϖ) (TauCeti.Iwasawa.charIdeal (PowerSeries O) M)

/-- Unfolding lemma for `charIdealInverted` (`def:char-ideal-inverted`). -/
theorem charIdealInverted_def (O : Type*) [CommRing O] (ϖ : O) (M : Type*)
    [AddCommGroup M] [Module (PowerSeries O) M] :
    charIdealInverted O ϖ M =
      Ideal.map (toLambdaInverted O ϖ) (TauCeti.Iwasawa.charIdeal (PowerSeries O) M) :=
  rfl

/-- The pushed-forward characteristic ideal of a subsingleton module is `⊤`
(`def:char-ideal-inverted`). -/
@[simp]
theorem charIdealInverted_of_subsingleton {O : Type*} [CommRing O] (ϖ : O) (M : Type*)
    [AddCommGroup M] [Module (PowerSeries O) M] [Subsingleton M] :
    charIdealInverted O ϖ M = ⊤ := by
  rw [charIdealInverted_def, TauCeti.Iwasawa.charIdeal_of_subsingleton, Ideal.map_top]

/-- Pseudo-null `O⟦X⟧`-modules have trivial characteristic ideal `⊤` in `LambdaInverted O ϖ`
(`def:char-ideal-inverted`). -/
@[simp]
theorem charIdealInverted_of_isPseudoNull {O : Type*} [CommRing O] (ϖ : O) {M : Type*}
    [AddCommGroup M] [Module (PowerSeries O) M]
    (hM : TauCeti.Iwasawa.IsPseudoNull (PowerSeries O) M) :
    charIdealInverted O ϖ M = ⊤ := by
  rw [charIdealInverted_def, hM.charIdeal_eq_top, Ideal.map_top]

/-- Invariance of `charIdealInverted` under pseudo-isomorphisms of `O⟦X⟧`-modules
(`def:char-ideal-inverted`). -/
theorem charIdealInverted_eq_of_isPseudoIsomorphism {O : Type*} [CommRing O] (ϖ : O)
    {M N : Type*} [AddCommGroup M] [Module (PowerSeries O) M]
    [AddCommGroup N] [Module (PowerSeries O) N]
    {f : M →ₗ[PowerSeries O] N} (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) :
    charIdealInverted O ϖ M = charIdealInverted O ϖ N := by
  rw [charIdealInverted_def, charIdealInverted_def, hf.charIdeal_eq]

/-- Invariance of `charIdealInverted` under `O⟦X⟧`-linear equivalence
(`def:char-ideal-inverted`). -/
theorem charIdealInverted_eq_of_linearEquiv {O : Type*} [CommRing O] (ϖ : O)
    {M N : Type*} [AddCommGroup M] [Module (PowerSeries O) M]
    [AddCommGroup N] [Module (PowerSeries O) N] (e : M ≃ₗ[PowerSeries O] N) :
    charIdealInverted O ϖ M = charIdealInverted O ϖ N := by
  rw [charIdealInverted_def, charIdealInverted_def, e.charIdeal_eq]

/-- **Multiplicativity of `charIdealInverted` in short exact sequences.** Given a short exact
sequence `0 → M₁ → M₂ → M₃ → 0` of `O⟦X⟧`-modules over a Noetherian commutative ring `O` with `M₂`
finitely generated and torsion, `charIdealInverted O ϖ M₂` equals the ideal product
`charIdealInverted O ϖ M₁ * charIdealInverted O ϖ M₃` (`thm:char-ideal-inverted-exact`). -/
theorem charIdealInverted_mul_of_exact {O : Type*} [CommRing O] [IsNoetherianRing O] (ϖ : O)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module (PowerSeries O) M₁]
    [AddCommGroup M₂] [Module (PowerSeries O) M₂]
    [AddCommGroup M₃] [Module (PowerSeries O) M₃]
    [Module.Finite (PowerSeries O) M₂] (hM₂ : Module.IsTorsion (PowerSeries O) M₂)
    {f : M₁ →ₗ[PowerSeries O] M₂} {g : M₂ →ₗ[PowerSeries O] M₃}
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    charIdealInverted O ϖ M₂ = charIdealInverted O ϖ M₁ * charIdealInverted O ϖ M₃ := by
  rw [charIdealInverted_def, charIdealInverted_def, charIdealInverted_def]
  rw [TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hM₂ hfg hf hg, Ideal.map_mul]

/-- Characteristic ideal in `LambdaInverted O ϖ` of a cyclic quotient `O⟦X⟧ ⧸ (f)` when `O⟦X⟧` is
a Noetherian unique factorization domain (`thm:char-ideal-inverted-exact`). -/
theorem charIdealInverted_quotient_span_singleton {O : Type*} [CommRing O] [IsDomain O]
    [IsNoetherianRing O] [UniqueFactorizationMonoid (PowerSeries O)] (ϖ : O)
    {f : PowerSeries O} (hf : f ≠ 0) :
    charIdealInverted O ϖ (PowerSeries O ⧸ Ideal.span {f}) =
      Ideal.span {toLambdaInverted O ϖ f} := by
  rw [charIdealInverted_def, TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf, Ideal.map_span,
    Set.image_singleton]

/-- Over any discrete valuation ring `O`, `O⟦X⟧` is automatically a regular local ring of Krull
dimension two and hence factorial, so `charIdealInverted O ϖ (O⟦X⟧ ⧸ (f)) = (f)` for every `f ≠ 0`
(`thm:char-ideal-inverted-exact`). -/
theorem charIdealInverted_quotient_span_singleton_dvr {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (ϖ : O) {f : PowerSeries O} (hf : f ≠ 0) :
    charIdealInverted O ϖ (PowerSeries O ⧸ Ideal.span {f}) =
      Ideal.span {toLambdaInverted O ϖ f} := by
  have hufd : UniqueFactorizationMonoid (PowerSeries O) :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  exact charIdealInverted_quotient_span_singleton ϖ hf

/-- Over any discrete valuation ring `O`, `charIdealInverted O ϖ M` is always a principal ideal of
`LambdaInverted O ϖ` (`thm:char-ideal-inverted-exact`). -/
theorem charIdealInverted_isPrincipal {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (ϖ : O) (M : Type*)
    [AddCommGroup M] [Module (PowerSeries O) M] :
    (charIdealInverted O ϖ M).IsPrincipal := by
  have hufd : UniqueFactorizationMonoid (PowerSeries O) :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨g, hg⟩ := (TauCeti.Iwasawa.charIdeal_isPrincipal
    (A := PowerSeries O) (M := M)).principal
  refine ⟨toLambdaInverted O ϖ g, ?_⟩
  rw [charIdealInverted_def, hg, Ideal.map_span, Set.image_singleton]

/-- **Elimination of `ϖ ^ μ` in `Λ[1/ϖ]`.** Over an adically complete discrete valuation ring `O`
with uniformizer `ϖ`, the vertical factor `C (ϖ ^ muInvariant O M)` becomes a unit in
`LambdaInverted O ϖ`, so `charIdealInverted O ϖ M` is generated by the image of the Iwasawa
characteristic polynomial `TauCeti.Iwasawa.charPoly O M` evaluated at `PowerSeries.X`
(`thm:char-ideal-inverted-charpoly`). -/
theorem charIdealInverted_eq_span_charPoly {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) {M : Type*} [AddCommGroup M] [Module (PowerSeries O) M]
    (hM : Module.IsTorsion (PowerSeries O) M) :
    charIdealInverted O ϖ M =
      Ideal.span {(toLambdaInverted O ϖ
        (Polynomial.aeval PowerSeries.X (TauCeti.Iwasawa.charPoly O M)))} := by
  rw [charIdealInverted_def, TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM,
    Ideal.map_span, Set.image_singleton, map_mul, coe_poly_eq_aeval_X]
  have hunit :
      IsUnit (toLambdaInverted O ϖ (PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M))) :=
    lambdaInvPid_isUnit_C_pow ϖ (TauCeti.Iwasawa.muInvariant O M)
  obtain ⟨u, hu⟩ := hunit
  rw [← hu, mul_comm (u : LambdaInverted O ϖ)]
  exact Ideal.span_singleton_mul_right_unit u.isUnit _

/-- For every torsion `O⟦X⟧`-module `M` over an adically complete discrete valuation ring `O` with
uniformizer `ϖ`, `charIdealInverted O ϖ M` is nonzero (`≠ ⊥`) because `charPoly O M` is monic
(`thm:char-ideal-inverted-charpoly`). -/
theorem charIdealInverted_ne_bot {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) {M : Type*} [AddCommGroup M] [Module (PowerSeries O) M]
    (hM : Module.IsTorsion (PowerSeries O) M) :
    charIdealInverted O ϖ M ≠ ⊥ := by
  rw [charIdealInverted_eq_span_charPoly hϖ hM, ← coe_poly_eq_aeval_X, Ne,
    Ideal.span_singleton_eq_bot, lambdaInvPid_toLambdaInverted_eq_zero_iff hϖ.ne_zero,
    Polynomial.coe_eq_zero_iff]
  exact (TauCeti.Iwasawa.monic_charPoly (O := O) (M := M)).ne_zero

/-- For a torsion `O⟦X⟧`-module `M` over an adically complete discrete valuation ring `O` with
uniformizer `ϖ`, `charIdealInverted O ϖ M = ⊤` holds if and only if `charPoly O M = 1`
(`thm:char-ideal-inverted-charpoly`). -/
theorem charIdealInverted_eq_top_iff_charPoly_eq_one {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) {M : Type*} [AddCommGroup M] [Module (PowerSeries O) M]
    (hM : Module.IsTorsion (PowerSeries O) M) :
    charIdealInverted O ϖ M = ⊤ ↔ TauCeti.Iwasawa.charPoly O M = 1 := by
  rw [charIdealInverted_eq_span_charPoly hϖ hM, Ideal.span_singleton_eq_top]
  exact lambdaInvPid_isUnit_distinguished_iff_eq_one hϖ TauCeti.Iwasawa.isDistinguishedAt_charPoly

/-- For a torsion `O⟦X⟧`-module `M` over an adically complete discrete valuation ring `O` with
uniformizer `ϖ`, `charIdealInverted O ϖ M = ⊤` holds if and only if `lambdaInvariant O M = 0`
(`thm:char-ideal-inverted-charpoly`). -/
theorem charIdealInverted_eq_top_iff_lambdaInvariant_eq_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) {M : Type*} [AddCommGroup M] [Module (PowerSeries O) M]
    (hM : Module.IsTorsion (PowerSeries O) M) :
    charIdealInverted O ϖ M = ⊤ ↔ TauCeti.Iwasawa.lambdaInvariant O M = 0 := by
  rw [charIdealInverted_eq_top_iff_charPoly_eq_one hϖ hM, TauCeti.Iwasawa.lambdaInvariant_def]
  refine ⟨fun h1 ↦ by rw [h1, Polynomial.natDegree_one], fun hdeg ↦ ?_⟩
  exact Polynomial.eq_one_of_monic_natDegree_zero TauCeti.Iwasawa.monic_charPoly hdeg

/-! ### 4. Principal Ideal Order vs. Divisibility and Cancellation Calculus in `Λ[1/ϖ]` -/

/-- For a principal ideal `Ideal.span {a}` in `LambdaInverted O ϖ`, ideal divisibility
`Ideal.span {a} ∣ B` is equivalent to the reverse ideal inclusion `B ≤ Ideal.span {a}`
(`lem:lambda-inverted-dvd-iff-le`). -/
theorem lambdaInvPid_span_dvd_iff_le {O : Type*} [CommRing O] {ϖ : O}
    (a : LambdaInverted O ϖ) (B : Ideal (LambdaInverted O ϖ)) :
    Ideal.span {a} ∣ B ↔ B ≤ Ideal.span {a} := by
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro ⟨C, rfl⟩
    exact Ideal.mul_le_left
  · let C : Ideal (LambdaInverted O ϖ) :=
      Submodule.comap (LinearMap.mulLeft (LambdaInverted O ϖ) a) B
    refine ⟨C, le_antisymm ?_ ?_⟩
    · intro b hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (hle hb)
      have hcC : c ∈ C := by
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        exact hb
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hcC
    · rw [Ideal.mul_le]
      intro r hr c hc
      obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp hr
      have hac : a * c ∈ B := by
        rwa [Submodule.mem_comap, LinearMap.mulLeft_apply] at hc
      have hmul : a * x * c = x * (a * c) := by ring
      rw [hmul]
      exact B.mul_mem_left x hac

/-- For any principal ideal `A` of `LambdaInverted O ϖ`, `A ∣ B` holds if and only if `B ≤ A`
(`lem:lambda-inverted-dvd-iff-le`). -/
theorem lambdaInvPid_dvd_iff_le_of_isPrincipal {O : Type*} [CommRing O] {ϖ : O}
    (A B : Ideal (LambdaInverted O ϖ)) (hA : A.IsPrincipal) :
    A ∣ B ↔ B ≤ A := by
  obtain ⟨a, rfl⟩ := hA.principal
  exact lambdaInvPid_span_dvd_iff_le a B

/-- Over a discrete valuation ring `O`, `charIdealInverted O ϖ M ∣ B` holds if and only if
`B ≤ charIdealInverted O ϖ M` (`lem:lambda-inverted-dvd-iff-le`). -/
theorem charIdealInverted_dvd_iff_le {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} {M : Type*} [AddCommGroup M] [Module (PowerSeries O) M]
    (B : Ideal (LambdaInverted O ϖ)) :
    charIdealInverted O ϖ M ∣ B ↔ B ≤ charIdealInverted O ϖ M :=
  lambdaInvPid_dvd_iff_le_of_isPrincipal (charIdealInverted O ϖ M) B
    (charIdealInverted_isPrincipal ϖ M)

/-- Over a discrete valuation ring `O`, `charIdealInverted O ϖ M` divides the principal ideal
generated by `toLambdaInverted O ϖ Lp` if and only if `toLambdaInverted O ϖ Lp` lies in
`charIdealInverted O ϖ M` (`lem:lambda-inverted-dvd-iff-le`). -/
theorem charIdealInverted_dvd_span_iff_mem {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} {M : Type*} [AddCommGroup M] [Module (PowerSeries O) M]
    (Lp : PowerSeries O) :
    charIdealInverted O ϖ M ∣ Ideal.span {toLambdaInverted O ϖ Lp} ↔
      toLambdaInverted O ϖ Lp ∈ charIdealInverted O ϖ M := by
  rw [charIdealInverted_dvd_iff_le, Ideal.span_singleton_le_iff_mem]

/-- Order cancellation for multiplication by a nonzero principal ideal `Ideal.span {a}` in the
integral domain `LambdaInverted O ϖ` (`lem:lambda-inverted-principal-cancel`). -/
theorem lambdaInvPid_span_mul_le_iff {O : Type*} [CommRing O] [IsDomain O] {ϖ : O}
    (hϖ : ϖ ≠ 0) {a : LambdaInverted O ϖ} (ha : a ≠ 0)
    (A B : Ideal (LambdaInverted O ϖ)) :
    Ideal.span {a} * A ≤ Ideal.span {a} * B ↔ A ≤ B := by
  have : IsDomain (LambdaInverted O ϖ) := lambdaInvPid_isDomain hϖ
  refine ⟨fun hle x hx ↦ ?_, fun hle ↦ Ideal.mul_mono_right hle⟩
  have hax : a * x ∈ Ideal.span {a} * B :=
    hle (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hx)
  have hsub : Ideal.span {a} * B ≤
      Submodule.map (LinearMap.mulLeft (LambdaInverted O ϖ) a) B := by
    rw [Ideal.mul_le]
    intro r hr b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
    refine ⟨c * b, B.mul_mem_left c hb, ?_⟩
    rw [LinearMap.mulLeft_apply]
    ring
  obtain ⟨b, hbB, hab⟩ := Submodule.mem_map.mp (hsub hax)
  rw [LinearMap.mulLeft_apply] at hab
  have hbx : b = x := mul_left_cancel₀ ha hab
  rwa [← hbx]

/-- Equality cancellation `Ideal.span {a} * A = Ideal.span {a} * B → A = B` for a nonzero element
`a` in the integral domain `LambdaInverted O ϖ` (`lem:lambda-inverted-principal-cancel`). -/
theorem lambdaInvPid_span_mul_cancel {O : Type*} [CommRing O] [IsDomain O] {ϖ : O}
    (hϖ : ϖ ≠ 0) {a : LambdaInverted O ϖ} (ha : a ≠ 0)
    {A B : Ideal (LambdaInverted O ϖ)} (h : Ideal.span {a} * A = Ideal.span {a} * B) :
    A = B := by
  refine le_antisymm ?_ ?_
  · exact (lambdaInvPid_span_mul_le_iff hϖ ha A B).mp h.le
  · exact (lambdaInvPid_span_mul_le_iff hϖ ha B A).mp h.ge

/-- Direct three-term divisibility transfer in `LambdaInverted O ϖ`: if `I * J = Ideal.span {Lp}`
and `K ∣ I` (i.e. `I ≤ K` when `K` is principal), then `K * J ∣ Ideal.span {Lp}` and
`Ideal.span {Lp} ≤ K * J` (`lem:lambda-inverted-principal-cancel`). -/
theorem lambdaInvPid_mul_dvd_of_mul_eq_span {O : Type*} [CommRing O] {ϖ : O}
    {I J K : Ideal (LambdaInverted O ϖ)} {Lp : LambdaInverted O ϖ}
    (hmul : I * J = Ideal.span {Lp}) (hdvd : K ∣ I) :
    K * J ∣ Ideal.span {Lp} ∧ Ideal.span {Lp} ≤ K * J := by
  obtain ⟨C, rfl⟩ := hdvd
  have hprod : Ideal.span {Lp} = K * J * C := by
    rw [← hmul, mul_assoc, mul_comm C J, ← mul_assoc]
  refine ⟨⟨C, hprod⟩, ?_⟩
  rw [hprod]
  exact Ideal.mul_le_left

/-- **Four-term principal ideal cancellation in `LambdaInverted O ϖ`.** If `I = Ideal.span {a}`
with `a ≠ 0`, `K` is principal, `I * J = K * L`, and `K ∣ I`, then cancelling `K` yields `J ∣ L`
and `L ≤ J` (`lem:lambda-inverted-principal-cancel`). -/
theorem lambdaInvPid_dvd_of_mul_cancel {O : Type*} [CommRing O] [IsDomain O] {ϖ : O}
    (hϖ : ϖ ≠ 0) {I J K L : Ideal (LambdaInverted O ϖ)} {a : LambdaInverted O ϖ}
    (hI : I = Ideal.span {a}) (ha : a ≠ 0) (hK : K.IsPrincipal)
    (hmul : I * J = K * L) (hdvd : K ∣ I) :
    J ∣ L ∧ L ≤ J := by
  have : IsDomain (LambdaInverted O ϖ) := lambdaInvPid_isDomain hϖ
  obtain ⟨k, rfl⟩ := hK.principal
  obtain ⟨C, hIC⟩ := hdvd
  have ha_mem : a ∈ Ideal.span {k} := by
    have haI : a ∈ I := by
      rw [hI]
      exact Ideal.mem_span_singleton_self a
    rw [hIC] at haI
    exact Ideal.mul_le_left haI
  obtain ⟨c₀, hac₀⟩ := Ideal.mem_span_singleton.mp ha_mem
  have hk0 : k ≠ 0 := left_ne_zero_of_mul (hac₀ ▸ ha)
  have heq : Ideal.span {k} * (C * J) = Ideal.span {k} * L := by
    rw [← mul_assoc, ← hIC, hmul]
  have hCJ : C * J = L := lambdaInvPid_span_mul_cancel hϖ hk0 heq
  have hJC : L = J * C := by
    rw [← hCJ, mul_comm]
  refine ⟨⟨C, hJC⟩, ?_⟩
  rw [hJC]
  exact Ideal.mul_le_left

/-- Three-term module-level divisibility transfer for `charIdealInverted`: if
`charIdealInverted O ϖ M₁ * J = Ideal.span {toLambdaInverted O ϖ Lp}` and
`charIdealInverted O ϖ M₃ ∣ charIdealInverted O ϖ M₁`, then `charIdealInverted O ϖ M₃ * J`
divides (and contains) `Ideal.span {toLambdaInverted O ϖ Lp}`
(`thm:char-ideal-inverted-mul-cancel`). -/
theorem charIdealInverted_mul_dvd_span_of_dvd {O : Type*} [CommRing O] (ϖ : O)
    {M₁ M₃ : Type*} [AddCommGroup M₁] [Module (PowerSeries O) M₁]
    [AddCommGroup M₃] [Module (PowerSeries O) M₃]
    {J : Ideal (LambdaInverted O ϖ)} {Lp : PowerSeries O}
    (hmul : charIdealInverted O ϖ M₁ * J = Ideal.span {toLambdaInverted O ϖ Lp})
    (hdvd : charIdealInverted O ϖ M₃ ∣ charIdealInverted O ϖ M₁) :
    charIdealInverted O ϖ M₃ * J ∣ Ideal.span {toLambdaInverted O ϖ Lp} ∧
      Ideal.span {toLambdaInverted O ϖ Lp} ≤ charIdealInverted O ϖ M₃ * J := by
  obtain ⟨C, hC⟩ := hdvd
  have hprod : Ideal.span {toLambdaInverted O ϖ Lp} = charIdealInverted O ϖ M₃ * J * C := by
    rw [← hmul, hC, mul_assoc, mul_comm C J, ← mul_assoc]
  refine ⟨⟨C, hprod⟩, ?_⟩
  rw [hprod]
  exact Ideal.mul_le_left

/-- **Kato's Theorem 14.2(2) algebraic `Λ[1/ϖ]` cancellation theorem.** Over an adically complete
discrete valuation ring `O` with uniformizer `ϖ`, let `M_z`, `X_f`, and `X_str` be torsion
`O⟦X⟧`-modules satisfying the Poitou--Tate multiplicative identity
`charIdealInverted O ϖ M_z * charIdealInverted O ϖ X_f =`
`charIdealInverted O ϖ X_str * Ideal.span {toLambdaInverted O ϖ Lp}` together with Kolyvagin's
Euler-system divisibility `charIdealInverted O ϖ X_str ∣ charIdealInverted O ϖ M_z`. Then
`charIdealInverted O ϖ X_f` divides `Ideal.span {toLambdaInverted O ϖ Lp}` and contains
`toLambdaInverted O ϖ Lp` (`thm:char-ideal-inverted-mul-cancel`). -/
theorem charIdealInverted_dvd_of_mul_cancel {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) {M_z X_f X_str : Type*}
    [AddCommGroup M_z] [Module (PowerSeries O) M_z]
    [AddCommGroup X_f] [Module (PowerSeries O) X_f]
    [AddCommGroup X_str] [Module (PowerSeries O) X_str]
    (hMz : Module.IsTorsion (PowerSeries O) M_z) (Lp : PowerSeries O)
    (hmul : charIdealInverted O ϖ M_z * charIdealInverted O ϖ X_f =
      charIdealInverted O ϖ X_str * Ideal.span {toLambdaInverted O ϖ Lp})
    (hdvd : charIdealInverted O ϖ X_str ∣ charIdealInverted O ϖ M_z) :
    charIdealInverted O ϖ X_f ∣ Ideal.span {toLambdaInverted O ϖ Lp} ∧
      Ideal.span {toLambdaInverted O ϖ Lp} ≤ charIdealInverted O ϖ X_f := by
  let a := toLambdaInverted O ϖ
    (Polynomial.aeval PowerSeries.X (TauCeti.Iwasawa.charPoly O M_z))
  have hI : charIdealInverted O ϖ M_z = Ideal.span {a} :=
    charIdealInverted_eq_span_charPoly hϖ hMz
  have hne_bot : charIdealInverted O ϖ M_z ≠ ⊥ := charIdealInverted_ne_bot hϖ hMz
  have ha0 : a ≠ 0 := by
    intro h0
    apply hne_bot
    rw [hI, h0, Ideal.span_singleton_eq_bot]
  exact lambdaInvPid_dvd_of_mul_cancel hϖ.ne_zero hI ha0
    (charIdealInverted_isPrincipal ϖ X_str) hmul hdvd

/-- **Coupled two-short-exact-sequence Poitou--Tate divisibility in `Λ[1/ϖ]`.** Given short exact
sequences `0 → M_z → M_loc → M_coker → 0` and `0 → M_coker → X_f → X_str → 0` of finitely
generated torsion `O⟦X⟧`-modules over a Noetherian commutative ring `O`, if
`charIdealInverted O ϖ M_loc = Ideal.span {toLambdaInverted O ϖ Lp}` and
`charIdealInverted O ϖ X_str ∣ charIdealInverted O ϖ M_z`, then
`charIdealInverted O ϖ X_f ∣ Ideal.span {toLambdaInverted O ϖ Lp}` and
`Ideal.span {toLambdaInverted O ϖ Lp} ≤ charIdealInverted O ϖ X_f`
(`thm:char-ideal-inverted-mul-cancel`). -/
theorem charIdealInverted_dvd_of_two_exact {O : Type*} [CommRing O] [IsNoetherianRing O] (ϖ : O)
    {M_z M_loc M_coker X_f X_str : Type*}
    [AddCommGroup M_z] [Module (PowerSeries O) M_z]
    [AddCommGroup M_loc] [Module (PowerSeries O) M_loc] [Module.Finite (PowerSeries O) M_loc]
    [AddCommGroup M_coker] [Module (PowerSeries O) M_coker]
    [AddCommGroup X_f] [Module (PowerSeries O) X_f] [Module.Finite (PowerSeries O) X_f]
    [AddCommGroup X_str] [Module (PowerSeries O) X_str]
    (hM_loc : Module.IsTorsion (PowerSeries O) M_loc)
    (hX_f : Module.IsTorsion (PowerSeries O) X_f)
    {f₁ : M_z →ₗ[PowerSeries O] M_loc} {g₁ : M_loc →ₗ[PowerSeries O] M_coker}
    (hex₁ : Function.Exact f₁ g₁) (hf₁ : Function.Injective f₁) (hg₁ : Function.Surjective g₁)
    {f₂ : M_coker →ₗ[PowerSeries O] X_f} {g₂ : X_f →ₗ[PowerSeries O] X_str}
    (hex₂ : Function.Exact f₂ g₂) (hf₂ : Function.Injective f₂) (hg₂ : Function.Surjective g₂)
    (Lp : PowerSeries O)
    (hloc_span : charIdealInverted O ϖ M_loc = Ideal.span {toLambdaInverted O ϖ Lp})
    (hdvd : charIdealInverted O ϖ X_str ∣ charIdealInverted O ϖ M_z) :
    charIdealInverted O ϖ X_f ∣ Ideal.span {toLambdaInverted O ϖ Lp} ∧
      Ideal.span {toLambdaInverted O ϖ Lp} ≤ charIdealInverted O ϖ X_f := by
  have h1 := charIdealInverted_mul_of_exact ϖ hM_loc hex₁ hf₁ hg₁
  have h2 := charIdealInverted_mul_of_exact ϖ hX_f hex₂ hf₂ hg₂
  rw [hloc_span] at h1
  have hXf_comm : charIdealInverted O ϖ X_f =
      charIdealInverted O ϖ X_str * charIdealInverted O ϖ M_coker := by
    rw [h2, mul_comm]
  rw [hXf_comm]
  exact charIdealInverted_mul_dvd_span_of_dvd ϖ h1.symm hdvd

/-- **Iwasawa `λ`-invariant bound from `Λ[1/ϖ]` divisibility.** Over an adically complete discrete
valuation ring `O` with uniformizer `ϖ`, if `M` is a torsion `O⟦X⟧`-module and
`charIdealInverted O ϖ M` divides `Ideal.span {toLambdaInverted O ϖ Lp}` for a nonzero series
`Lp ∈ O⟦X⟧`, then `TauCeti.Iwasawa.lambdaInvariant O M ≤ Lp.lambdaInvariant`
(`cor:char-ideal-inverted-lambda-bound`). -/
theorem charIdealInverted_lambdaInvariant_le_of_dvd_span {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) {M : Type*} [AddCommGroup M] [Module (PowerSeries O) M]
    (hM : Module.IsTorsion (PowerSeries O) M) {Lp : PowerSeries O} (hLp : Lp ≠ 0)
    (hdvd : charIdealInverted O ϖ M ∣ Ideal.span {toLambdaInverted O ϖ Lp}) :
    TauCeti.Iwasawa.lambdaInvariant O M ≤ Lp.lambdaInvariant := by
  have hle : Ideal.span {toLambdaInverted O ϖ Lp} ≤ charIdealInverted O ϖ M :=
    (charIdealInverted_dvd_iff_le _).mp hdvd
  rw [charIdealInverted_eq_span_charPoly hϖ hM, ← coe_poly_eq_aeval_X] at hle
  have hmem := (Ideal.span_singleton_le_iff_mem _).mp hle
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem
  obtain ⟨⟨g, s⟩, hgs⟩ :=
    IsLocalization.surj (Submonoid.powers (PowerSeries.C ϖ : PowerSeries O)) z
  obtain ⟨k, hk⟩ := s.2
  have hs_eq : (s : PowerSeries O) = PowerSeries.C ϖ ^ k := hk.symm
  let F := TauCeti.Iwasawa.charPoly O M
  have hinj := lambdaInvPid_toLambdaInverted_injective hϖ.ne_zero
  have hloc_eq : toLambdaInverted O ϖ (PowerSeries.C (ϖ ^ k) * Lp) =
      toLambdaInverted O ϖ ((F : PowerSeries O) * g) := by
    rw [map_mul, map_mul, map_pow]
    calc
      toLambdaInverted O ϖ (PowerSeries.C ϖ ^ k) * toLambdaInverted O ϖ Lp
        = toLambdaInverted O ϖ (PowerSeries.C ϖ ^ k) *
            (toLambdaInverted O ϖ (F : PowerSeries O) * z) := by
          rw [hz]
      _ = toLambdaInverted O ϖ (F : PowerSeries O) *
            (z * toLambdaInverted O ϖ (PowerSeries.C ϖ ^ k)) := by ring
      _ = toLambdaInverted O ϖ (F : PowerSeries O) * toLambdaInverted O ϖ g := by
          have hgs' : z * toLambdaInverted O ϖ (s : PowerSeries O) = toLambdaInverted O ϖ g := hgs
          rw [hs_eq] at hgs'
          rw [hgs']
  have heq : PowerSeries.C (ϖ ^ k) * Lp = (F : PowerSeries O) * g := hinj hloc_eq
  have hpow0 : ϖ ^ k ≠ 0 := pow_ne_zero k hϖ.ne_zero
  have hC0 : (PowerSeries.C (ϖ ^ k) : PowerSeries O) ≠ 0 := by
    intro hc
    have hc0 : PowerSeries.coeff 0 (PowerSeries.C (ϖ ^ k) : PowerSeries O) = 0 := by
      rw [hc, map_zero]
    rw [PowerSeries.coeff_zero_C] at hc0
    exact hpow0 hc0
  have hprod0 : PowerSeries.C (ϖ ^ k) * Lp ≠ 0 := mul_ne_zero hC0 hLp
  have hF0 : (F : PowerSeries O) ≠ 0 := left_ne_zero_of_mul (heq ▸ hprod0)
  have hg0 : g ≠ 0 := right_ne_zero_of_mul (heq ▸ hprod0)
  have hlam_eq := congrArg PowerSeries.lambdaInvariant heq
  rw [PowerSeries.lambdaInvariant_C_mul hpow0 Lp,
    PowerSeries.lambdaInvariant_mul hF0 hg0] at hlam_eq
  have hWF : (F : PowerSeries O).IsWeierstrassFactorization F 1 :=
    ⟨TauCeti.Iwasawa.isDistinguishedAt_charPoly, isUnit_one, (mul_one _).symm⟩
  have hF_lam : (F : PowerSeries O).lambdaInvariant = TauCeti.Iwasawa.lambdaInvariant O M := by
    rw [TauCeti.Iwasawa.lambdaInvariant_def, ← hWF.natDegree_eq_lambdaInvariant]
  omega

/-- **Unit-zeta vanishing in `Λ[1/ϖ]`.** If `toLambdaInverted O ϖ Lp` is a unit in
`LambdaInverted O ϖ` and `charIdealInverted O ϖ M` divides `Ideal.span {toLambdaInverted O ϖ Lp}`,
then `charIdealInverted O ϖ M = ⊤`, `charPoly O M = 1`, and `lambdaInvariant O M = 0`
(`cor:char-ideal-inverted-lambda-bound`). -/
theorem charIdealInverted_eq_top_of_dvd_unit_span {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) {M : Type*} [AddCommGroup M] [Module (PowerSeries O) M]
    (hM : Module.IsTorsion (PowerSeries O) M) {Lp : PowerSeries O}
    (hunit : IsUnit (toLambdaInverted O ϖ Lp))
    (hdvd : charIdealInverted O ϖ M ∣ Ideal.span {toLambdaInverted O ϖ Lp}) :
    charIdealInverted O ϖ M = ⊤ ∧
      TauCeti.Iwasawa.charPoly O M = 1 ∧
      TauCeti.Iwasawa.lambdaInvariant O M = 0 := by
  have htop_span : Ideal.span {toLambdaInverted O ϖ Lp} = ⊤ :=
    Ideal.span_singleton_eq_top.mpr hunit
  have hle : (⊤ : Ideal (LambdaInverted O ϖ)) ≤ charIdealInverted O ϖ M := by
    rw [← htop_span]
    exact (charIdealInverted_dvd_iff_le _).mp hdvd
  have htop : charIdealInverted O ϖ M = ⊤ := top_le_iff.mp hle
  refine ⟨htop, ?_, ?_⟩
  · exact (charIdealInverted_eq_top_iff_charPoly_eq_one hϖ hM).mp htop
  · exact (charIdealInverted_eq_top_iff_lambdaInvariant_eq_zero hϖ hM).mp htop

/-! ### 5. Unconditional `ℤ_[p]⟦X⟧` Non-Vacuity Producers and Vertical `μ > 0` Sharpness -/

/-- Concrete rank-one horizontal `ℤ_[p]⟦X⟧`-torsion quotient `ℤ_[p]⟦X⟧ ⧸ (X - p)`
(`def:lambda-inverted-padic-models`). -/
abbrev lambdaInvPidHorizontalMod (p : ℕ) [Fact p.Prime] : Type :=
  PowerSeries ℤ_[p] ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])}

/-- Concrete mixed vertical-and-horizontal `ℤ_[p]⟦X⟧`-torsion quotient `ℤ_[p]⟦X⟧ ⧸ (p(X - p))`
(`def:lambda-inverted-padic-models`). -/
abbrev lambdaInvPidMixedMod (p : ℕ) [Fact p.Prime] : Type :=
  PowerSeries ℤ_[p] ⧸
    Ideal.span {PowerSeries.C (p : ℤ_[p]) * (PowerSeries.X - PowerSeries.C (p : ℤ_[p]))}

/-- Concrete purely vertical `μ = 1` `ℤ_[p]⟦X⟧`-torsion quotient `ℤ_[p]⟦X⟧ ⧸ (p)`
(`def:lambda-inverted-padic-models`). -/
abbrev lambdaInvPidVerticalMod (p : ℕ) [Fact p.Prime] : Type :=
  PowerSeries ℤ_[p] ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p])}

/-- Private helper: `X - C p ≠ 0` in `ℤ_[p]⟦X⟧`. -/
private lemma X_sub_C_p_ne_zero (p : ℕ) [Fact p.Prime] :
    (PowerSeries.X - PowerSeries.C (p : ℤ_[p]) : PowerSeries ℤ_[p]) ≠ 0 := by
  intro h
  have hc : PowerSeries.coeff 1 (PowerSeries.X - PowerSeries.C (p : ℤ_[p]) : PowerSeries ℤ_[p]) =
      0 := by
    rw [h, map_zero]
  rw [map_sub, PowerSeries.coeff_one_X, PowerSeries.coeff_C] at hc
  simp at hc

/-- Private helper: `C p ≠ 0` in `ℤ_[p]⟦X⟧`. -/
private lemma C_p_ne_zero (p : ℕ) [Fact p.Prime] :
    (PowerSeries.C (p : ℤ_[p]) : PowerSeries ℤ_[p]) ≠ 0 := by
  intro h
  have hc : PowerSeries.coeff 0 (PowerSeries.C (p : ℤ_[p]) : PowerSeries ℤ_[p]) = 0 := by
    rw [h, map_zero]
  rw [PowerSeries.coeff_zero_C] at hc
  exact (PadicInt.irreducible_p (p := p)).ne_zero hc

/-- Private helper: `Polynomial.X - Polynomial.C p` is distinguished at the maximal ideal of
`ℤ_[p]` and distinct from `1`. -/
private lemma isDistinguished_poly_X_sub_p (p : ℕ) [Fact p.Prime] :
    (Polynomial.X - Polynomial.C (p : ℤ_[p])).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧
      (Polynomial.X - Polynomial.C (p : ℤ_[p]) : Polynomial ℤ_[p]) ≠ 1 := by
  refine ⟨⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X_sub_C _⟩, ?_⟩
  · have hdeg : (Polynomial.X - Polynomial.C (p : ℤ_[p])).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    rw [hdeg, Nat.lt_one_iff] at hk
    subst hk
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
      Ideal.neg_mem_iff]
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  · intro h1
    have hdeg1 := congrArg Polynomial.natDegree h1
    rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_one] at hdeg1
    exact one_ne_zero hdeg1

/-- **Producer 1 (`ℤ_[p]⟦X⟧ ⧸ (X - p)`).** In `LambdaInverted ℤ_[p] p`, the characteristic ideal
of `lambdaInvPidHorizontalMod p` is generated by `X - C p`, is strictly proper (`≠ ⊤`), and is
nonzero (`≠ ⊥`) (`ex:lambda-inverted-horizontal-producer`). -/
theorem lambdaInvPid_charIdealInverted_horizontalMod (p : ℕ) [Fact p.Prime] :
    charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidHorizontalMod p) =
        Ideal.span {(toLambdaInverted ℤ_[p] (p : ℤ_[p])
          (PowerSeries.X - PowerSeries.C (p : ℤ_[p])))} ∧
      charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidHorizontalMod p) ≠ ⊤ ∧
      charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidHorizontalMod p) ≠ ⊥ := by
  have hspan := charIdealInverted_quotient_span_singleton_dvr (p : ℤ_[p]) (X_sub_C_p_ne_zero p)
  obtain ⟨hdist, hne1⟩ := isDistinguished_poly_X_sub_p p
  have haeval : Polynomial.aeval (PowerSeries.X : PowerSeries ℤ_[p])
      (Polynomial.X - Polynomial.C (p : ℤ_[p])) =
      PowerSeries.X - PowerSeries.C (p : ℤ_[p]) := by
    simp
  refine ⟨hspan, ?_, ?_⟩
  · rw [hspan, Ne, Ideal.span_singleton_eq_top, ← haeval,
      lambdaInvPid_isUnit_distinguished_iff_eq_one PadicInt.irreducible_p hdist]
    exact hne1
  · rw [hspan, Ne, Ideal.span_singleton_eq_bot,
      lambdaInvPid_toLambdaInverted_eq_zero_iff (PadicInt.irreducible_p (p := p)).ne_zero]
    exact X_sub_C_p_ne_zero p

/-- **Integral characteristic ideal of Producer 2 (`ℤ_[p]⟦X⟧ ⧸ (p(X - p))`).** Integrally in
`ℤ_[p]⟦X⟧`, the characteristic ideal of `lambdaInvPidMixedMod p` is `(p(X - p))` and fails to
divide `(X - p)` because `p` is not a unit in `ℤ_[p]⟦X⟧`
(`ex:lambda-inverted-mixed-producer`). -/
theorem lambdaInvPid_charIdeal_mixedMod_integral (p : ℕ) [Fact p.Prime] :
    TauCeti.Iwasawa.charIdeal (PowerSeries ℤ_[p]) (lambdaInvPidMixedMod p) =
        Ideal.span {PowerSeries.C (p : ℤ_[p]) * (PowerSeries.X - PowerSeries.C (p : ℤ_[p]))} ∧
      ¬ (TauCeti.Iwasawa.charIdeal (PowerSeries ℤ_[p]) (lambdaInvPidMixedMod p) ∣
          Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])}) := by
  have hufd : UniqueFactorizationMonoid (PowerSeries ℤ_[p]) :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hprod_ne :
      (PowerSeries.C (p : ℤ_[p]) * (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) :
        PowerSeries ℤ_[p]) ≠ 0 :=
    mul_ne_zero (C_p_ne_zero p) (X_sub_C_p_ne_zero p)
  have hchar := TauCeti.Iwasawa.charIdeal_quotient_span_singleton hprod_ne
  refine ⟨hchar, ?_⟩
  rw [hchar]
  rintro ⟨C, hC⟩
  have hle : Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])} ≤
      Ideal.span {PowerSeries.C (p : ℤ_[p]) * (PowerSeries.X - PowerSeries.C (p : ℤ_[p]))} := by
    rw [hC]
    exact Ideal.mul_le_left
  have hmem := (Ideal.span_singleton_le_iff_mem _).mp hle
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  have hmul : (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) * (1 - PowerSeries.C (p : ℤ_[p]) * q) =
      0 := by
    calc
      (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) * (1 - PowerSeries.C (p : ℤ_[p]) * q)
        = (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) -
            PowerSeries.C (p : ℤ_[p]) * (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) * q := by
          ring
      _ = 0 := sub_eq_zero.mpr hq
  have hunit_C : PowerSeries.C (p : ℤ_[p]) * q = 1 := by
    have hsub0 := (mul_eq_zero.mp hmul).resolve_left (X_sub_C_p_ne_zero p)
    exact (sub_eq_zero.mp hsub0).symm
  have hp_unit : IsUnit (p : ℤ_[p]) := by
    refine isUnit_iff_exists_inv.mpr ⟨PowerSeries.constantCoeff q, ?_⟩
    have hc := congrArg PowerSeries.constantCoeff hunit_C
    simpa using hc
  exact (PadicInt.irreducible_p (p := p)).not_isUnit hp_unit

/-- **Producer 2 (`ℤ_[p]⟦X⟧ ⧸ (p(X - p))` in `Λ[1/p]`).** Inverting `p` strips the vertical factor
`p` cleanly, identifying `charIdealInverted ℤ_[p] p (lambdaInvPidMixedMod p)` with the strictly
proper horizontal principal ideal `(X - p)` (`ex:lambda-inverted-mixed-producer`). -/
theorem lambdaInvPid_charIdealInverted_mixedMod (p : ℕ) [Fact p.Prime] :
    charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidMixedMod p) =
        Ideal.span {(toLambdaInverted ℤ_[p] (p : ℤ_[p])
          (PowerSeries.X - PowerSeries.C (p : ℤ_[p])))} ∧
      charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidMixedMod p) ≠ ⊤ := by
  have hprod_ne :
      (PowerSeries.C (p : ℤ_[p]) * (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) :
        PowerSeries ℤ_[p]) ≠ 0 :=
    mul_ne_zero (C_p_ne_zero p) (X_sub_C_p_ne_zero p)
  have hspan := charIdealInverted_quotient_span_singleton_dvr (p : ℤ_[p]) hprod_ne
  obtain ⟨u, hu⟩ := lambdaInvPid_isUnit_C (p : ℤ_[p])
  have hstrip : charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidMixedMod p) =
      Ideal.span {(toLambdaInverted ℤ_[p] (p : ℤ_[p])
        (PowerSeries.X - PowerSeries.C (p : ℤ_[p])))} := by
    rw [hspan, map_mul, ← hu, mul_comm (u : LambdaInverted ℤ_[p] (p : ℤ_[p]))]
    exact Ideal.span_singleton_mul_right_unit u.isUnit _
  obtain ⟨hhoriz_eq, hhoriz_ne_top, -⟩ := lambdaInvPid_charIdealInverted_horizontalMod p
  refine ⟨hstrip, ?_⟩
  rwa [hstrip, ← hhoriz_eq]

/-- Unconditional witness instantiating `charIdealInverted_dvd_of_mul_cancel` on the nontrivial
`ℤ_[p]⟦X⟧`-modules `lambdaInvPidMixedMod p` and `lambdaInvPidHorizontalMod p` with
`Lp = C p * (X - C p)` (`ex:lambda-inverted-mixed-producer`). -/
private theorem lambdaInvPid_mixed_cancellation_witness (p : ℕ) [Fact p.Prime] :
    let Lp : PowerSeries ℤ_[p] :=
      PowerSeries.C (p : ℤ_[p]) * (PowerSeries.X - PowerSeries.C (p : ℤ_[p]))
    charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidMixedMod p) ∣
        Ideal.span {toLambdaInverted ℤ_[p] (p : ℤ_[p]) Lp} ∧
      Ideal.span {toLambdaInverted ℤ_[p] (p : ℤ_[p]) Lp} ≤
        charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidMixedMod p) ∧
      charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidMixedMod p) ≠ ⊤ := by
  intro Lp
  have hprod_ne : Lp ≠ 0 := mul_ne_zero (C_p_ne_zero p) (X_sub_C_p_ne_zero p)
  have htors : Module.IsTorsion (PowerSeries ℤ_[p]) (lambdaInvPidMixedMod p) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self Lp)
      (mem_nonZeroDivisors_of_ne_zero hprod_ne)
  obtain ⟨hmixed_eq, hmixed_ne_top⟩ := lambdaInvPid_charIdealInverted_mixedMod p
  obtain ⟨hhoriz_eq, -, -⟩ := lambdaInvPid_charIdealInverted_horizontalMod p
  have hLp_span : Ideal.span {toLambdaInverted ℤ_[p] (p : ℤ_[p]) Lp} =
      charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidMixedMod p) := by
    rw [← charIdealInverted_quotient_span_singleton_dvr (p : ℤ_[p]) hprod_ne]
  have hmul : charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidMixedMod p) *
        charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidMixedMod p) =
      charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidHorizontalMod p) *
        Ideal.span {toLambdaInverted ℤ_[p] (p : ℤ_[p]) Lp} := by
    rw [hLp_span, hmixed_eq, hhoriz_eq]
  have hdvd : charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidHorizontalMod p) ∣
      charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidMixedMod p) := by
    rw [hmixed_eq, hhoriz_eq]
  obtain ⟨hdvd_out, hle_out⟩ :=
    charIdealInverted_dvd_of_mul_cancel PadicInt.irreducible_p htors Lp hmul hdvd
  exact ⟨hdvd_out, hle_out, hmixed_ne_top⟩

/-- **Vertical `μ > 0` sharpness theorem (necessity of `p`-inversion in Kato Theorem 14.2(2)).**
For the vertical torsion module `M_vert = ℤ_[p]⟦X⟧ ⧸ (p)`:
1. Integrally in `ℤ_[p]⟦X⟧`, `charIdeal (ℤ_[p]⟦X⟧) M_vert = (p) ≠ ⊤`, so integral divisibility
   `charIdeal (ℤ_[p]⟦X⟧) M_vert ∣ (1)` fails when `L_p = 1`.
2. In `LambdaInverted ℤ_[p] p`, `charIdealInverted ℤ_[p] p M_vert = ⊤ = Ideal.span {1}`, restoring
   divisibility without assuming `μ = 0` (`thm:lambda-inverted-vertical-sharpness`). -/
theorem lambdaInvPid_vertical_sharpness (p : ℕ) [Fact p.Prime] :
    TauCeti.Iwasawa.charIdeal (PowerSeries ℤ_[p]) (lambdaInvPidVerticalMod p) =
        Ideal.span {PowerSeries.C (p : ℤ_[p])} ∧
      TauCeti.Iwasawa.charIdeal (PowerSeries ℤ_[p]) (lambdaInvPidVerticalMod p) ≠ ⊤ ∧
      ¬ (TauCeti.Iwasawa.charIdeal (PowerSeries ℤ_[p]) (lambdaInvPidVerticalMod p) ∣
          Ideal.span {(1 : PowerSeries ℤ_[p])}) ∧
      charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidVerticalMod p) = ⊤ ∧
      charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidVerticalMod p) =
        Ideal.span {(1 : LambdaInverted ℤ_[p] (p : ℤ_[p]))} := by
  have hufd : UniqueFactorizationMonoid (PowerSeries ℤ_[p]) :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hchar := TauCeti.Iwasawa.charIdeal_quotient_span_singleton (C_p_ne_zero p)
  have hne_top : Ideal.span {PowerSeries.C (p : ℤ_[p])} ≠ (⊤ : Ideal (PowerSeries ℤ_[p])) :=
    (PadicInt.isPrime_span_C_p (p := p)).ne_top
  have hnot_dvd : ¬ (Ideal.span {PowerSeries.C (p : ℤ_[p])} ∣
      Ideal.span {(1 : PowerSeries ℤ_[p])}) := by
    rintro ⟨C, hC⟩
    have hle : Ideal.span {(1 : PowerSeries ℤ_[p])} ≤ Ideal.span {PowerSeries.C (p : ℤ_[p])} := by
      rw [hC]
      exact Ideal.mul_le_left
    rw [Ideal.span_singleton_one] at hle
    exact hne_top (top_le_iff.mp hle)
  have hinv : charIdealInverted ℤ_[p] (p : ℤ_[p]) (lambdaInvPidVerticalMod p) = ⊤ := by
    rw [charIdealInverted_def, hchar, Ideal.map_span, Set.image_singleton,
      lambdaInvPid_span_C_eq_top]
  refine ⟨hchar, ?_, ?_, hinv, ?_⟩
  · rwa [hchar]
  · rwa [hchar]
  · rw [hinv, Ideal.span_singleton_one]

end PaperLib.NumberTheory.Iwasawa.KatoSelmer

end
