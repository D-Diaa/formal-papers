/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.ArtinBridge
public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.SiegelLowerBound
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet

import Mathlib.Algebra.Field.Shrink
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.Chebotarev.FixedField.FiberCount
import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Orthogonality
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Effective Chebotarev Least-Prime Theorem (Lagarias–Montgomery–Odlyzko)

This module completes the unconditional proof under standard Lean axioms of the effective
Chebotarev least-prime
theorem (`lagariasMontgomeryOdlyzko_least_prime_proved`) in three stages:

1. **Abelian / cyclic case** (`exists_abelian_least_prime`): for any finite abelian Galois
   extension `L / E` in `Type 0` with `[L : ℚ] > 1` and any `σ ∈ Gal(L / E)`, averaging
   `smoothedExplicitFormula` over `χ : Gal(L / E) →* ℂˣ` weighted by `(χ σ)⁻¹` and combining
   the classical zero-free region (`ZeroFree`), Deuring–Heilbronn zero repulsion (`ZeroRepulsion`),
   the effective Siegel zero lower bound (`SiegelLowerBound`), Takagi–Artin factorization and
   non-degree-1 prime-power bounds (`ArtinBridge`) produces an unramified degree-1 prime ideal
   `𝔓` of `𝓞 E` in `frobeniusPrimeSet E L (ConjClasses.mk σ)` with
   `|d_L| < Ideal.absNorm 𝔓.asIdeal ≤ |d_L| ^ (10 ^ 25)`.
2. **General Galois reduction in `Type 0`** (`exists_galois_least_prime_zero`): Deuring reduction
   to the cyclic extension `L / L ^ ⟨σ⟩` and prime contraction via
   `NumberField.Chebotarev.inertiaDeg_eq_one_iff_under_mem_frobeniusPrimeSet`.
3. **Universe-polymorphic theorem** (`lagariasMontgomeryOdlyzko_least_prime_proved`): direct
   handling of `[L : ℚ] = 1` and universe descent via `Shrink.{0}` for `[L : ℚ] > 1`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField Set
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField nonZeroDivisors

namespace NumberField.Chebotarev

/-! ### 1. Elementary algebraic and analytic helper lemmas -/

section Helpers

private theorem isUnramifiedAt_of_prime_absNorm_gt_discr
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {𝔓 : HeightOneSpectrum (𝓞 K)}
    (hp : (Ideal.absNorm 𝔓.asIdeal).Prime)
    (hgt : (NumberField.discr L).natAbs < Ideal.absNorm 𝔓.asIdeal)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) Q := by
  have hnot_hi : 𝔓 ∉ TauCeti.higherDegreePrimes K :=
    mt TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.mp (not_not.mpr hp)
  have hf1 : Ideal.inertiaDeg 𝔓.asIdeal ℤ = 1 := by
    have hpos := Ideal.inertiaDeg_pos 𝔓.asIdeal ℤ
    rw [TauCeti.mem_higherDegreePrimes] at hnot_hi
    omega
  have hq_eq : TauCeti.rationalPrimeBelow 𝔓 = Ideal.absNorm 𝔓.asIdeal := by
    rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow, hf1, pow_one]
  have hndvd : ¬ ((TauCeti.rationalPrimeBelow 𝔓 : ℤ) ∣ NumberField.discr L) := by
    intro hdvd
    have hnat : TauCeti.rationalPrimeBelow 𝔓 ∣ (NumberField.discr L).natAbs :=
      Int.natCast_dvd.mp hdvd
    have hpos : 0 < (NumberField.discr L).natAbs :=
      Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)
    have hle : TauCeti.rationalPrimeBelow 𝔓 ≤ (NumberField.discr L).natAbs :=
      Nat.le_of_dvd hpos hnat
    omega
  have hur_in : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(TauCeti.rationalPrimeBelow 𝔓 : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L)
      (Nat.prime_iff_prime_int.mp (TauCeti.prime_rationalPrimeBelow 𝔓))).mp hndvd
  have hQ_under : Q.under ℤ = Ideal.span {(TauCeti.rationalPrimeBelow 𝔓 : ℤ)} := by
    rw [← TauCeti.under_eq_span_rationalPrimeBelow 𝔓, ← Ideal.under_under (B := 𝓞 K) Q,
      Ideal.LiesOver.over (p := 𝔓.asIdeal) (P := Q)]
  have : Q.LiesOver (Ideal.span {(TauCeti.rationalPrimeBelow 𝔓 : ℤ)}) := ⟨hQ_under.symm⟩
  have : Algebra.IsUnramifiedAt ℤ Q :=
    TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn (S := 𝓞 L) hur_in Q
  exact Algebra.IsUnramifiedAt.of_restrictScalars ℤ Q

private theorem norm_monoidHom_apply_eq_one {G : Type*} [Group G] [Finite G]
    (χ : G →* ℂˣ) (g : G) : ‖(χ g : ℂ)‖ = 1 := by
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  have hpos : 0 < orderOf g := hfin.orderOf_pos
  have h1 : ((χ g : ℂ) ^ orderOf g) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have hn1 : ‖(χ g : ℂ)‖ ^ orderOf g = 1 := by
    rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp hn1

private theorem norm_inv_monoidHom_apply_eq_one {G : Type*} [Group G] [Finite G]
    (χ : G →* ℂˣ) (g : G) : ‖(((χ g)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  simpa [map_inv] using norm_monoidHom_apply_eq_one χ g⁻¹

open scoped IsMulCommutative in
private theorem sum_one_monoidHom_eq_card {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L] :
    (∑ _ : (L ≃ₐ[E] L) →* ℂˣ, (1 : ℝ)) = (Nat.card (L ≃ₐ[E] L) : ℝ) := by
  classical
  have hexp : Monoid.exponent (L ≃ₐ[E] L) ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have : NeZero ((Monoid.exponent (L ≃ₐ[E] L) : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr hexp⟩
  have h : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
        (((χ 1)⁻¹ : ℂˣ) : ℂ) * ((χ 1 : ℂˣ) : ℂ)) =
      if (1 : L ≃ₐ[E] L) = 1 then (Nat.card (L ≃ₐ[E] L) : ℂ) else 0 :=
    CommGroup.sum_inv_mul_monoidHom_apply_eq_ite _ _
  simp only [map_one, inv_one, Units.val_one, mul_one, ↓reduceIte] at h
  have hre := congrArg Complex.re h
  simpa using hre

private theorem two_pow_twenty_le_exp_twenty : (2 : ℝ) ^ (20 : ℕ) ≤ Real.exp 20 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ (20 : ℕ) ≤ (Real.exp 1) ^ (20 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h2 20
    _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num

private theorem exp_neg_twenty_le : Real.exp (-20 : ℝ) ≤ 1 / 100 := by
  have h100 : (100 : ℝ) ≤ Real.exp 20 := by
    linarith [two_pow_twenty_le_exp_twenty, show (100 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) by norm_num]
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h100

private theorem explicit_err_bound {L₀ : ℝ} (hL₀ : 1 < L₀) :
    let ω₁ : ℝ := (10 : ℝ) ^ 23 * L₀
    let m₂ : ℕ := Nat.ceil ((70000000 : ℝ) * L₀)
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    L₀ * (4402 * L₀ * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) ≤
      (1 / 100 : ℝ) * Real.exp (-60000025 * L₀) := by
  intro ω₁ m₂ X
  have hω₁_ge : (2 : ℝ) ≤ ω₁ := by dsimp only [ω₁]; nlinarith
  have hdiv_le : 2 / ω₁ ≤ 1 := (div_le_one (by linarith)).mpr hω₁_ge
  have hpow4 : (2 / ω₁) ^ 4 ≤ 1 := by
    have hnn : 0 ≤ 2 / ω₁ := by positivity
    exact pow_le_one₀ hnn hdiv_le
  have hX_ge : 4 * (10 : ℝ) ^ 23 * L₀ ≤ X := by
    dsimp only [X, ω₁]
    linarith [Nat.cast_nonneg (α := ℝ) m₂]
  have hLsq : L₀ ^ 2 ≤ Real.exp (2 * L₀) := by
    have h1 : L₀ ≤ Real.exp L₀ := by linarith [Real.add_one_le_exp L₀]
    calc L₀ ^ 2 ≤ (Real.exp L₀) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      _ = Real.exp (2 * L₀) := by rw [sq, ← Real.exp_add]; ring_nf
  have hC_le : (880400 : ℝ) ≤ Real.exp (20 * L₀) := by
    have hmono : Real.exp 20 ≤ Real.exp (20 * L₀) := Real.exp_le_exp.mpr (by linarith)
    linarith [two_pow_twenty_le_exp_twenty, show (880400 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) by norm_num]
  have hexp_le : Real.exp (22 * L₀ - X) ≤ Real.exp (-60000025 * L₀) :=
    Real.exp_le_exp.mpr (by linarith)
  have hprod : 880400 * L₀ ^ 2 * Real.exp (-X) ≤ Real.exp (-60000025 * L₀) := by
    calc 880400 * L₀ ^ 2 * Real.exp (-X)
        ≤ Real.exp (20 * L₀) * Real.exp (2 * L₀) * Real.exp (-X) := by
          have h1 : 880400 * L₀ ^ 2 ≤ Real.exp (20 * L₀) * Real.exp (2 * L₀) :=
            mul_le_mul hC_le hLsq (by positivity) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (22 * L₀ - X) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-60000025 * L₀) := hexp_le
  have hleft : L₀ * (4402 * L₀ * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) ≤
      8804 * L₀ ^ 2 * Real.exp (-X) := by
    have hnn : 0 ≤ 4402 * L₀ ^ 2 * Real.exp (-X) := by positivity
    nlinarith
  linarith

private theorem nonDegOne_err_bound {L₀ : ℝ} (hL₀ : 1 < L₀) :
    let ω₁ : ℝ := (10 : ℝ) ^ 23 * L₀
    let m₂ : ℕ := Nat.ceil ((70000000 : ℝ) * L₀)
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    30 * L₀ * (X / ω₁) * Real.exp (-X / 4) ≤ (1 / 100 : ℝ) * Real.exp (-60000025 * L₀) := by
  intro ω₁ m₂ X
  have hω₁_pos : 0 < ω₁ := by dsimp only [ω₁]; positivity
  have hm₂_le : (m₂ : ℝ) ≤ 70000001 * L₀ := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 70000000 * L₀ by positivity)
    linarith
  have hX_le : X ≤ 5 * ω₁ := by
    dsimp only [X, ω₁]
    linarith
  have hX_div : X / ω₁ ≤ 5 := (div_le_iff₀ hω₁_pos).mpr hX_le
  have hX_ge : 4 * (10 : ℝ) ^ 23 * L₀ ≤ X := by
    dsimp only [X, ω₁]
    linarith [Nat.cast_nonneg (α := ℝ) m₂]
  have hL_le : L₀ ≤ Real.exp L₀ := by linarith [Real.add_one_le_exp L₀]
  have hC_le : (15000 : ℝ) ≤ Real.exp (20 * L₀) := by
    have hmono : Real.exp 20 ≤ Real.exp (20 * L₀) := Real.exp_le_exp.mpr (by linarith)
    linarith [two_pow_twenty_le_exp_twenty, show (15000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) by norm_num]
  have hprod : 15000 * L₀ * Real.exp (-X / 4) ≤ Real.exp (-60000025 * L₀) := by
    calc 15000 * L₀ * Real.exp (-X / 4)
        ≤ Real.exp (20 * L₀) * Real.exp L₀ * Real.exp (-X / 4) := by
          have h1 : 15000 * L₀ ≤ Real.exp (20 * L₀) * Real.exp L₀ :=
            mul_le_mul hC_le hL_le (by linarith) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (21 * L₀ - X / 4) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-60000025 * L₀) := Real.exp_le_exp.mpr (by linarith)
  have hleft : 30 * L₀ * (X / ω₁) * Real.exp (-X / 4) ≤ 150 * L₀ * Real.exp (-X / 4) := by
    have hnn : 0 ≤ 30 * L₀ * Real.exp (-X / 4) := by positivity
    nlinarith
  linarith

private theorem far_zero_err_bound {L₀ : ℝ} (hL₀ : 1 < L₀) :
    let ω₁ : ℝ := (10 : ℝ) ^ 23 * L₀
    let m₂ : ℕ := Nat.ceil ((70000000 : ℝ) * L₀)
    (1200 * L₀ / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ ≤ (1 / 100 : ℝ) * Real.exp (-60000025 * L₀) := by
  intro ω₁ m₂
  have hω₁_pos : 0 < ω₁ := by dsimp only [ω₁]; positivity
  have hcoef : 1200 * L₀ / ω₁ ^ 4 ≤ 1 / 100 := by
    rw [div_le_iff₀ (pow_pos hω₁_pos 4)]
    have h1 : (10 : ℝ) ^ 23 * L₀ ≤ ω₁ := le_rfl
    have h4 : (10 : ℝ) ^ 23 * L₀ ≤ ω₁ ^ 4 := by
      have hge1 : 1 ≤ ω₁ := by dsimp only [ω₁]; nlinarith
      calc (10 : ℝ) ^ 23 * L₀ = ω₁ := rfl
        _ = ω₁ * 1 := (mul_one _).symm
        _ ≤ ω₁ * ω₁ ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hge1) hω₁_pos.le
        _ = ω₁ ^ 4 := by ring
    nlinarith
  have hm₂_ge : 70000000 * L₀ ≤ (m₂ : ℝ) := Nat.le_ceil _
  have hpow : (1 / 4 : ℝ) ^ m₂ ≤ Real.exp (-60000025 * L₀) := by
    have h14 : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [h14, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hlog4 : 1 < Real.log 4 := by
      have hexp : Real.exp 1 < (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp
    nlinarith
  exact mul_le_mul hcoef hpow (by positivity) (by norm_num)

private theorem near_zero_bound_no_siegel {L₀ : ℝ} (hL₀ : 1 < L₀) :
    12 * Real.exp (-4 * ((10 : ℝ) ^ 23 * L₀) * (1 / (40000 * L₀))) ≤ 1 / 100 := by
  have hL0_ne : L₀ ≠ 0 := by linarith
  have harg : -4 * ((10 : ℝ) ^ 23 * L₀) * (1 / (40000 * L₀)) = -((10 : ℝ) ^ 19) := by
    field_simp [hL0_ne]; norm_num
  rw [harg]
  have hle : Real.exp (-((10 : ℝ) ^ 19)) ≤ Real.exp (-20 : ℝ) :=
    Real.exp_le_exp.mpr (by norm_num)
  have hexp20 : 12 * Real.exp (-20 : ℝ) ≤ 1 / 100 := by
    rw [Real.exp_neg]
    have h1200 : (1200 : ℝ) ≤ Real.exp 20 := by
      linarith [two_pow_twenty_le_exp_twenty, show (1200 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) by norm_num]
    have hinv : (Real.exp 20)⁻¹ ≤ (1200 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1200
    linarith
  exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans hexp20

private theorem near_zero_bound_siegel {L₀ β₁ : ℝ} (hL₀ : 1 < L₀) (hβ₁_lt : β₁ < 1)
    (hgap : 1 - β₁ < 1 / ((10 : ℝ) ^ 22 * L₀))
    (hSiegel : Real.exp (-60000025 * L₀) ≤ 1 - β₁) :
    let ω₁ : ℝ := (10 : ℝ) ^ 23 * L₀
    let m₂ : ℕ := Nat.ceil ((70000000 : ℝ) * L₀)
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    let δ : ℝ := min (1 / 2 : ℝ)
      ((1 / (120000000 * L₀)) * Real.log (1 / (12000000000 * L₀ * (1 - β₁))))
    let G : ℝ := min (1 / 2 : ℝ) (X * (1 - β₁) / 2)
    Real.exp (-60000025 * L₀) ≤ G ∧ 12 * Real.exp (-4 * ω₁ * δ) ≤ G / 100 := by
  intro ω₁ m₂ X δ G
  have hL₀_pos : 0 < L₀ := by linarith
  have h1β_pos : 0 < 1 - β₁ := by linarith
  have hX_ge : 4 * (10 : ℝ) ^ 23 * L₀ ≤ X := by
    dsimp only [X, ω₁]
    linarith [Nat.cast_nonneg (α := ℝ) m₂]
  have hE_le_half : Real.exp (-60000025 * L₀) ≤ 1 / 2 := by
    have : Real.exp (-60000025 * L₀) ≤ Real.exp (-20 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    linarith [exp_neg_twenty_le]
  have hE_le_G : Real.exp (-60000025 * L₀) ≤ G := by
    refine le_min hE_le_half ?_
    have hX1 : 2 ≤ X := by linarith
    nlinarith
  have h100_le_G : 100 * L₀ * (1 - β₁) ≤ G := by
    refine le_min ?_ ?_
    · have hmul : L₀ * (1 - β₁) < 1 / (10 : ℝ) ^ 22 := by
        have h1 := mul_lt_mul_of_pos_left hgap hL₀_pos
        have heq : L₀ * (1 / ((10 : ℝ) ^ 22 * L₀)) = 1 / (10 : ℝ) ^ 22 := by
          field_simp [hL₀_pos.ne']
        rwa [heq] at h1
      linarith [show (100 : ℝ) * (1 / (10 : ℝ) ^ 22) ≤ 1 / 2 by norm_num]
    · nlinarith
  refine ⟨hE_le_G, ?_⟩
  rcases min_cases (1 / 2 : ℝ)
      ((1 / (120000000 * L₀)) * Real.log (1 / (12000000000 * L₀ * (1 - β₁)))) with
    ⟨hδ_eq, _⟩ | ⟨hδ_eq, _⟩
  · have hδ : δ = 1 / 2 := hδ_eq
    rw [hδ]
    have hle : 12 * Real.exp (-4 * ω₁ * (1 / 2)) ≤ (1 / 100 : ℝ) * Real.exp (-60000025 * L₀) := by
      have h1200 : (1200 : ℝ) ≤ Real.exp 20 := by
        linarith [two_pow_twenty_le_exp_twenty, show (1200 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) by norm_num]
      have hprod : 1200 * Real.exp (-4 * ω₁ * (1 / 2)) ≤ Real.exp (-60000025 * L₀) := by
        calc 1200 * Real.exp (-4 * ω₁ * (1 / 2))
            ≤ Real.exp 20 * Real.exp (-4 * ω₁ * (1 / 2)) :=
              mul_le_mul_of_nonneg_right h1200 (Real.exp_pos _).le
          _ = Real.exp (20 - 2 * ω₁) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-60000025 * L₀) := by
              refine Real.exp_le_exp.mpr ?_
              dsimp only [ω₁]; linarith
      linarith
    linarith
  · have hδ : δ = (1 / (120000000 * L₀)) * Real.log (1 / (12000000000 * L₀ * (1 - β₁))) := hδ_eq
    set u : ℝ := 12000000000 * L₀ * (1 - β₁)
    have hu_pos : 0 < u := by dsimp only [u]; positivity
    have hu_lt : u < 12 * (10 : ℝ) ^ 9 / (10 : ℝ) ^ 22 := by
      have hmul : L₀ * (1 - β₁) < 1 / (10 : ℝ) ^ 22 := by
        have h1 := mul_lt_mul_of_pos_left hgap hL₀_pos
        have heq : L₀ * (1 / ((10 : ℝ) ^ 22 * L₀)) = 1 / (10 : ℝ) ^ 22 := by
          field_simp [hL₀_pos.ne']
        rwa [heq] at h1
      dsimp only [u]
      nlinarith
    have hlog_pos : 0 < Real.log (1 / u) :=
      Real.log_pos ((one_lt_div hu_pos).mpr (lt_trans hu_lt (by norm_num)))
    have harg_eq : 4 * ω₁ * δ = ((10 : ℝ) ^ 16 / 3) * Real.log (1 / u) := by
      rw [hδ]; dsimp only [ω₁, u]; field_simp [hL₀_pos.ne']; ring
    have hexp_le : Real.exp (-4 * ω₁ * δ) ≤ u ^ 2 := by
      have hle : Real.exp (-4 * ω₁ * δ) ≤ Real.exp (-(2 * Real.log (1 / u))) := by
        refine Real.exp_le_exp.mpr ?_
        have hneg : -4 * ω₁ * δ = -(4 * ω₁ * δ) := by ring
        rw [hneg, harg_eq]
        nlinarith [show (2 : ℝ) ≤ (10 : ℝ) ^ 16 / 3 by norm_num]
      have hsimp : Real.exp (-(2 * Real.log (1 / u))) = u ^ 2 := by
        rw [Real.log_div one_ne_zero hu_pos.ne', Real.log_one, zero_sub]
        have heq : -(2 * -Real.log u) = (2 : ℕ) * Real.log u := by push_cast; ring
        rw [heq, Real.exp_nat_mul, Real.exp_log hu_pos]
      rwa [hsimp] at hle
    have hu2_le : 12 * u ^ 2 ≤ L₀ * (1 - β₁) := by
      have hstep : 12 * u ^ 2 ≤ 12 * (12 * (10 : ℝ) ^ 9 / (10 : ℝ) ^ 22) * u := by
        have : u ^ 2 ≤ (12 * (10 : ℝ) ^ 9 / (10 : ℝ) ^ 22) * u := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hu_lt.le hu_pos.le
        nlinarith
      have hconst : 12 * (12 * (10 : ℝ) ^ 9 / (10 : ℝ) ^ 22) * 12000000000 ≤ 1 := by norm_num
      dsimp only [u] at hstep ⊢
      have hnn : 0 ≤ L₀ * (1 - β₁) := by positivity
      nlinarith
    linarith

end Helpers

/-! ### 2. Abelian / cyclic effective Chebotarev least-prime theorem -/

section AbelianCase

/-- Core zero-sum dominance inequality for `L / E` abelian: the real part of the pole term minus
the character-weighted zero sum is bounded below by `(4 / 100) * exp (-60000025 * L₀)`. -/
private theorem zero_sum_gap_pos {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) :
    let L₀ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter L) 0
    let ω₁ : ℝ := (10 : ℝ) ^ 23 * L₀
    let m₂ : ℕ := Nat.ceil ((70000000 : ℝ) * L₀)
    (4 / 100 : ℝ) * Real.exp (-60000025 * L₀) <
      (1 - ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
        ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
          pairKernel ω₁ 4 4 m₂ ρ).re := by
  classical
  intro L₀ ω₁ m₂
  have hL₀ : 1 < L₀ := one_lt_logConductorHeight _ 0
  have hω₁_pos : 0 < ω₁ := by dsimp only [ω₁]; positivity
  have hω₁_ge : 1116 * L₀ ≤ ω₁ := by dsimp only [ω₁]; linarith
  have hE_pos : 0 < Real.exp (-60000025 * L₀) := Real.exp_pos _
  have hE_le_one : Real.exp (-60000025 * L₀) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hfar : (1200 * L₀ / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ ≤
      (1 / 100 : ℝ) * Real.exp (-60000025 * L₀) := far_zero_err_bound hL₀
  -- Summability of each character's zero sum and combined termwise sum.
  have hsum_χ : ∀ χ : (L ≃ₐ[E] L) →* ℂˣ,
      Summable (fun ρ : ℂ ↦ (((χ σ)⁻¹ : ℂˣ) : ℂ) *
        ((heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) * pairKernel ω₁ 4 4 m₂ ρ)) :=
    fun χ ↦ ((summable_norm_heckeZeroMult_mul_pairKernel (primitiveArtinCharacter E L χ)
      hω₁_pos (by norm_num : (0 : ℝ) < 4) (by decide : 4 ≤ 4) m₂).of_norm).mul_left _
  set Z : ℂ → ℂ := fun ρ ↦
    (∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
      (((χ σ)⁻¹ : ℂˣ) : ℂ) * (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ)) *
      pairKernel ω₁ 4 4 m₂ ρ
  have hZ_sum : Summable Z := by
    have hsum_all : Summable (fun ρ : ℂ ↦ ∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
        (((χ σ)⁻¹ : ℂˣ) : ℂ) *
          ((heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
            pairKernel ω₁ 4 4 m₂ ρ)) :=
      summable_sum fun χ _ ↦ hsum_χ χ
    refine hsum_all.congr fun ρ ↦ ?_
    dsimp only [Z]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ ↦ by ring
  have hswap : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
        ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
          pairKernel ω₁ 4 4 m₂ ρ) = ∑' ρ : ℂ, Z ρ := by
    calc ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
            ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
              pairKernel ω₁ 4 4 m₂ ρ
        = ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, ∑' ρ : ℂ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
            ((heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
              pairKernel ω₁ 4 4 m₂ ρ) :=
          Finset.sum_congr rfl fun χ _ ↦ tsum_mul_left.symm
      _ = ∑' ρ : ℂ, ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
            ((heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
              pairKernel ω₁ 4 4 m₂ ρ) :=
          (Summable.tsum_finsetSum fun χ _ ↦ hsum_χ χ).symm
      _ = ∑' ρ : ℂ, Z ρ := tsum_congr fun ρ ↦ by
          dsimp only [Z]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun χ _ ↦ by ring
  rw [hswap]
  have hZ_norm : ∀ ρ : ℂ, ‖Z ρ‖ ≤
      (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
        ‖pairKernel ω₁ 4 4 m₂ ρ‖ := fun ρ ↦ by
    dsimp only [Z]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
            (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ)‖
        ≤ ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, ‖(((χ σ)⁻¹ : ℂˣ) : ℂ) *
            (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ)‖ := norm_sum_le _ _
      _ = ∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
            (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℝ) := by
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [norm_mul, norm_inv_monoidHom_apply_eq_one, one_mul, Complex.norm_natCast]
      _ = (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) := by
          rw [heckeZeroMult_one_eq_sum_primitiveArtinCharacter (E := E) (L := L) ρ, Nat.cast_sum]
  have hdom_sum : Summable (fun ρ : ℂ ↦
      (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
        ‖pairKernel ω₁ 4 4 m₂ ρ‖) := by
    have h := summable_norm_heckeZeroMult_mul_pairKernel (1 : PrimitiveRayClassCharacter L)
      hω₁_pos (by norm_num : (0 : ℝ) < 4) (by decide : 4 ≤ 4) m₂
    exact h.congr fun ρ ↦ by rw [norm_mul, Complex.norm_natCast]
  -- Split by whether `ζ_L` has a zero in the classical zero-free region inside `‖1 - ρ‖ ≤ 2`.
  by_cases hex : ∃ ρ₁ : ℂ, heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ₁ ≠ 0 ∧
      1 - ρ₁.re ≤ 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ₁.im) ∧
      ‖(1 : ℂ) - ρ₁‖ ≤ 2
  · obtain ⟨ρ₁, hρ₁_nz, hρ₁_zf, _⟩ := hex
    have ⟨hρ₁_im, hρ₁_mult⟩ := heckeZeroMult_one_eq_one_of_zeroFree hρ₁_nz hρ₁_zf
    set β₁ : ℝ := ρ₁.re
    have hρ₁_eq : ρ₁ = (β₁ : ℂ) := Complex.ext rfl (by simp [hρ₁_im])
    rw [hρ₁_eq] at hρ₁_nz hρ₁_zf hρ₁_mult
    have hβ₁_re : 0 < β₁ ∧ β₁ < 1 := by
      simpa using re_mem_Ioo_of_heckeZeroMult_ne_zero _ hρ₁_nz
    have hβ₁_half : 1 / 2 < β₁ := by
      have h1 : 1 - β₁ ≤ 1 / (20000 * L₀) := by simpa [L₀] using hρ₁_zf
      have h2 : 1 / (20000 * L₀) ≤ 1 / 20000 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    -- Split `∑' ρ, Z ρ = Z β₁ + ∑'_{ρ ∉ {β₁}} Z ρ`.
    set S_exc : Finset ℂ := {(β₁ : ℂ)}
    have hsplit : ∑' ρ : ℂ, Z ρ =
        Z (β₁ : ℂ) + ∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ), Z ρ.1 := by
      have h := Summable.tsum_add_tsum_compl (s := (S_exc : Set ℂ))
        (hZ_sum.comp_injective Subtype.val_injective)
        (hZ_sum.comp_injective Subtype.val_injective)
      rw [← h, tsum_fintype]
      congr 1
      have hfin : ∑ x : (S_exc : Set ℂ), Z x.1 = ∑ x ∈ S_exc, Z x := Finset.sum_coe_sort S_exc Z
      rw [hfin, Finset.sum_singleton]
    have hZβ_re : (Z (β₁ : ℂ)).re ≤ (pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)).re := by
      have hpk_pos : 0 < (pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)).re :=
        pairKernel_ofReal_re_pos hω₁_pos (by norm_num) 4 m₂ β₁
      have hpk_im : (pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)).im = 0 :=
        pairKernel_ofReal_im_eq_zero hω₁_pos (by norm_num) 4 m₂ β₁
      have hpk_norm : ‖pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)‖ =
          (pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)).re := by
        rw [Complex.norm_def, Complex.normSq_apply, hpk_im, mul_zero, add_zero,
          Real.sqrt_mul_self hpk_pos.le]
      calc (Z (β₁ : ℂ)).re ≤ ‖Z (β₁ : ℂ)‖ := Complex.re_le_norm _
        _ ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₁ : ℂ) : ℝ) *
              ‖pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)‖ := hZ_norm (β₁ : ℂ)
        _ = (pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)).re := by
            rw [hρ₁_mult, Nat.cast_one, one_mul, hpk_norm]
    have htail_le : (∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ), Z ρ.1).re ≤
        ∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ),
          (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℝ) *
            ‖pairKernel ω₁ 4 4 m₂ ρ.1‖ := by
      have hZ_sub : Summable (fun ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ) ↦ Z ρ.1) :=
        hZ_sum.comp_injective Subtype.val_injective
      have hZ_sub_norm : Summable (fun ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ) ↦ ‖Z ρ.1‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ρ ↦ hZ_norm ρ.1)
          (hdom_sum.comp_injective Subtype.val_injective)
      calc (∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ), Z ρ.1).re
          ≤ ‖∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ), Z ρ.1‖ := Complex.re_le_norm _
        _ ≤ ∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ), ‖Z ρ.1‖ := norm_tsum_le_tsum_norm hZ_sub_norm
        _ ≤ ∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ),
              (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℝ) *
                ‖pairKernel ω₁ 4 4 m₂ ρ.1‖ :=
            hZ_sub_norm.tsum_le_tsum (fun ρ ↦ hZ_norm ρ.1)
              (hdom_sum.comp_injective Subtype.val_injective)
    set X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    set G : ℝ := min (1 / 2 : ℝ) (X * (1 - β₁) / 2)
    have hgap_main : G ≤ 1 - (pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)).re := by
      have h := one_sub_re_pairKernel_ge hω₁_pos (by norm_num : (0 : ℝ) < 4) 4 m₂ hβ₁_re.2
      have hXeq : ((4 : ℕ) : ℝ) * ω₁ + (m₂ : ℝ) * 4 = X := by dsimp only [X]; push_cast; ring
      rwa [hXeq] at h
    have hre_sub : (1 - ∑' ρ : ℂ, Z ρ).re ≥
        G - ∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ),
          (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℝ) *
            ‖pairKernel ω₁ 4 4 m₂ ρ.1‖ := by
      rw [hsplit, Complex.sub_re, Complex.one_re, Complex.add_re]
      linarith
    by_cases hmod : 1 / ((10 : ℝ) ^ 22 * L₀) ≤ 1 - β₁
    · -- Moderate Siegel zero: `G = 1 / 2` and classical zero-free gap suffices for other zeros.
      have hG_half : G = 1 / 2 := by
        refine min_eq_left ?_
        have hX_ge : 4 * (10 : ℝ) ^ 23 * L₀ ≤ X := by
          dsimp only [X, ω₁]; linarith [Nat.cast_nonneg (α := ℝ) m₂]
        have hprod : 1 / 2 ≤ (4 * (10 : ℝ) ^ 23 * L₀) * (1 / ((10 : ℝ) ^ 22 * L₀)) / 2 := by
          have heq : (4 * (10 : ℝ) ^ 23 * L₀) * (1 / ((10 : ℝ) ^ 22 * L₀)) / 2 = 20 := by
            field_simp [show L₀ ≠ 0 by linarith]; norm_num
          linarith
        have hmul : (4 * (10 : ℝ) ^ 23 * L₀) * (1 / ((10 : ℝ) ^ 22 * L₀)) ≤ X * (1 - β₁) :=
          mul_le_mul hX_ge hmod (by positivity) (by dsimp only [X, ω₁]; positivity)
        linarith
      have hsum_bd := tsum_heckeZeroMult_mul_norm_pairKernel_le (K := L) m₂
        (δ := 1 / (40000 * L₀)) hω₁_ge S_exc fun ρ hρ hnot hdist ↦ by
        have hne : ρ ≠ (β₁ : ℂ) := by simpa [S_exc] using hnot
        have hgt : 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im) <
            1 - ρ.re := by
          by_contra hle; push Not at hle
          exact hne (unique_zero_in_zeroFree_heckeL_one hρ hle hρ₁_nz hρ₁_zf)
        have him2 : |ρ.im| ≤ 2 := by
          have h := Complex.abs_im_le_norm ((1 : ℂ) - ρ)
          simpa using h.trans hdist
        have hLρ : logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im ≤ 2 * L₀ :=
          logConductorHeight_le_two_mul_zero _ him2
        have hLρ_pos : 0 < logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im :=
          lt_trans zero_lt_one (one_lt_logConductorHeight _ _)
        have hinv : 1 / (40000 * L₀) ≤
            1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact hinv.trans hgt.le
      have hnear : 12 * Real.exp (-4 * ω₁ * (1 / (40000 * L₀))) ≤ 1 / 100 :=
        near_zero_bound_no_siegel hL₀
      change _ ≤ 12 * Real.exp (-4 * ω₁ * (1 / (40000 * L₀))) +
          1200 * L₀ / ω₁ ^ 4 * (1 / 4) ^ m₂ at hsum_bd
      linarith
    · -- Extreme Siegel zero: use Deuring–Heilbronn + Siegel lower bound.
      push Not at hmod
      have hSiegel : Real.exp (-60000025 * L₀) ≤ 1 - β₁ := one_sub_siegelZero_ge hρ₁_nz
      have ⟨hE_le_G, hnear⟩ := near_zero_bound_siegel hL₀ hβ₁_re.2 hmod hSiegel
      set δ : ℝ := min (1 / 2 : ℝ)
        ((1 / (120000000 * L₀)) * Real.log (1 / (12000000000 * L₀ * (1 - β₁))))
      have hsum_bd := tsum_heckeZeroMult_mul_norm_pairKernel_le (K := L) m₂
        (δ := δ) hω₁_ge S_exc fun ρ hρ hnot hdist ↦ by
        have hne1 : ρ ≠ (β₁ : ℂ) := by simpa [S_exc] using hnot
        by_cases hne2 : ρ = ((1 - β₁ : ℝ) : ℂ)
        · rw [hne2]; simp only [Complex.ofReal_re]
          exact (min_le_left _ _).trans (by linarith)
        · have him2 : |ρ.im| ≤ 2 := by
            have h := Complex.abs_im_le_norm ((1 : ℂ) - ρ)
            simpa using h.trans hdist
          have hLρ_le : logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im ≤ 2 * L₀ :=
            logConductorHeight_le_two_mul_zero _ him2
          have hLρ_pos : 0 < logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im :=
            lt_trans zero_lt_one (one_lt_logConductorHeight _ _)
          have hDH := deuringHeilbronn_heckeL_one hρ₁_nz hρ hne1 hne2
          have harg_le : 1 / (12000000000 * L₀ * (1 - β₁)) ≤
              (1 / 6000000000 : ℝ) /
                ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im) := by
            have heq : (1 / 6000000000 : ℝ) /
                ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im) =
                1 / (6000000000 * (1 - β₁) *
                  logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im) := by
              field_simp [show 1 - β₁ ≠ 0 by linarith, hLρ_pos.ne']
            rw [heq]
            refine one_div_le_one_div_of_le (by have := hβ₁_re.2; positivity) ?_
            nlinarith [show 0 < 1 - β₁ by linarith]
          have harg_pos : 0 < 1 / (12000000000 * L₀ * (1 - β₁)) := by
            have := hβ₁_re.2; positivity
          have harg_gt1 : 1 < 1 / (12000000000 * L₀ * (1 - β₁)) := by
            rw [one_lt_div (by have := hβ₁_re.2; positivity)]
            have hmul : L₀ * (1 - β₁) < 1 / (10 : ℝ) ^ 22 := by
              have h1 := mul_lt_mul_of_pos_left hmod (by linarith : 0 < L₀)
              have heq : L₀ * (1 / ((10 : ℝ) ^ 22 * L₀)) = 1 / (10 : ℝ) ^ 22 := by
                field_simp [show L₀ ≠ 0 by linarith]
              rwa [heq] at h1
            nlinarith [show (12000000000 : ℝ) * (1 / (10 : ℝ) ^ 22) < 1 by norm_num]
          have hlog_le := Real.log_le_log harg_pos harg_le
          have hlog_pos : 0 < Real.log (1 / (12000000000 * L₀ * (1 - β₁))) := Real.log_pos harg_gt1
          have hdiv_le : (1 / (120000000 * L₀)) * Real.log (1 / (12000000000 * L₀ * (1 - β₁))) ≤
              (1 / 60000000 : ℝ) * Real.log ((1 / 6000000000 : ℝ) /
                ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im)) /
                logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im := by
            have hstep1 : (1 / (120000000 * L₀)) * Real.log (1 / (12000000000 * L₀ * (1 - β₁))) =
                (1 / 60000000 : ℝ) * Real.log (1 / (12000000000 * L₀ * (1 - β₁))) / (2 * L₀) := by
              field_simp [show L₀ ≠ 0 by linarith]; ring
            rw [hstep1]
            calc (1 / 60000000 : ℝ) * Real.log (1 / (12000000000 * L₀ * (1 - β₁))) / (2 * L₀)
                ≤ (1 / 60000000 : ℝ) * Real.log (1 / (12000000000 * L₀ * (1 - β₁))) /
                    logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im :=
                  div_le_div_of_nonneg_left (by positivity) hLρ_pos hLρ_le
              _ ≤ (1 / 60000000 : ℝ) * Real.log ((1 / 6000000000 : ℝ) /
                    ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im)) /
                    logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
                    hLρ_pos.le
          exact (min_le_right _ _).trans (hdiv_le.trans (hDH.trans (min_le_left _ _)))
      change Real.exp (-60000025 * L₀) ≤ G at hE_le_G
      change 12 * Real.exp (-4 * ω₁ * δ) ≤ G / 100 at hnear
      change _ ≤ 12 * Real.exp (-4 * ω₁ * δ) + 1200 * L₀ / ω₁ ^ 4 * (1 / 4) ^ m₂ at hsum_bd
      linarith
  · -- No Siegel zero in `‖1 - ρ‖ ≤ 2`: `S_exc = ∅`, `δ = 1 / (40000 * L₀)`.
    have hZ_norm_sum : Summable (fun ρ : ℂ ↦ ‖Z ρ‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hZ_norm hdom_sum
    have hre_le : (∑' ρ : ℂ, Z ρ).re ≤
        ∑' ρ : (((∅ : Finset ℂ) : Set ℂ)ᶜ : Set ℂ),
          (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℝ) *
            ‖pairKernel ω₁ 4 4 m₂ ρ.1‖ := by
      have heq : (∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
            ‖pairKernel ω₁ 4 4 m₂ ρ‖) =
          ∑' ρ : (((∅ : Finset ℂ) : Set ℂ)ᶜ : Set ℂ),
            (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℝ) *
              ‖pairKernel ω₁ 4 4 m₂ ρ.1‖ := by
        symm
        let e : (((∅ : Finset ℂ) : Set ℂ)ᶜ : Set ℂ) ≃ ℂ :=
          ⟨Subtype.val, fun z ↦ ⟨z, by simp⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
        exact e.tsum_eq fun ρ : ℂ ↦
          (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) * ‖pairKernel ω₁ 4 4 m₂ ρ‖
      rw [← heq]
      calc (∑' ρ : ℂ, Z ρ).re ≤ ‖∑' ρ : ℂ, Z ρ‖ := Complex.re_le_norm _
        _ ≤ ∑' ρ : ℂ, ‖Z ρ‖ := norm_tsum_le_tsum_norm hZ_norm_sum
        _ ≤ ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) *
              ‖pairKernel ω₁ 4 4 m₂ ρ‖ := hZ_norm_sum.tsum_le_tsum hZ_norm hdom_sum
    have hsum_bd := tsum_heckeZeroMult_mul_norm_pairKernel_le (K := L) m₂
      (δ := 1 / (40000 * L₀)) hω₁_ge ∅ fun ρ hρ _ hdist ↦ by
      have hgt : 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im) <
          1 - ρ.re := by
        by_contra hle; push Not at hle
        exact hex ⟨ρ, hρ, hle, hdist⟩
      have him2 : |ρ.im| ≤ 2 := by
        have h := Complex.abs_im_le_norm ((1 : ℂ) - ρ)
        simpa using h.trans hdist
      have hLρ : logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im ≤ 2 * L₀ :=
        logConductorHeight_le_two_mul_zero _ him2
      have hLρ_pos : 0 < logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im :=
        lt_trans zero_lt_one (one_lt_logConductorHeight _ _)
      have hinv : 1 / (40000 * L₀) ≤
          1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact hinv.trans hgt.le
    have hnear : 12 * Real.exp (-4 * ω₁ * (1 / (40000 * L₀))) ≤ 1 / 100 :=
      near_zero_bound_no_siegel hL₀
    change _ ≤ 12 * Real.exp (-4 * ω₁ * (1 / (40000 * L₀))) +
        1200 * L₀ / ω₁ ^ 4 * (1 / 4) ^ m₂ at hsum_bd
    rw [Complex.sub_re, Complex.one_re]
    linarith

open scoped IsMulCommutative in
/-- **Abelian effective Chebotarev least-prime theorem** (in `Type 0`): for any finite abelian
Galois extension `L / E` of number fields with `[L : ℚ] > 1` and any `σ ∈ Gal(L / E)`, there
exists an unramified degree-1 prime ideal `𝔓` of `𝓞 E` in `frobeniusPrimeSet E L (ConjClasses.mk σ)`
with `Nat.Prime (Ideal.absNorm 𝔓.asIdeal)` and
`|d_L| < Ideal.absNorm 𝔓.asIdeal ≤ |d_L| ^ (10 ^ 25)`. -/
theorem exists_abelian_least_prime (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (hdeg : 1 < Module.finrank ℚ L) (σ : L ≃ₐ[E] L) :
    ∃ 𝔓 : HeightOneSpectrum (𝓞 E),
      𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet E L (ConjClasses.mk σ) ∧
      Nat.Prime (Ideal.absNorm 𝔓.asIdeal) ∧
      (NumberField.discr L).natAbs < Ideal.absNorm 𝔓.asIdeal ∧
      (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤
        ((NumberField.discr L).natAbs : ℝ) ^ ((10 : ℝ) ^ 25) := by
  classical
  set L₀ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter L) 0
  have hL₀ : 1 < L₀ := one_lt_logConductorHeight _ 0
  set ω₁ : ℝ := (10 : ℝ) ^ 23 * L₀
  have hω₁_pos : 0 < ω₁ := by dsimp only [ω₁]; positivity
  set m₂ : ℕ := Nat.ceil ((70000000 : ℝ) * L₀)
  have hm₂_pos : 1 ≤ m₂ := by
    have : (1 : ℝ) < (m₂ : ℝ) := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
    exact_mod_cast this.le
  set X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
  set M : ℕ := Nat.floor (Real.exp (2 * X))
  have hlogD_gt1 : 1 < Real.log ((NumberField.discr L).natAbs : ℝ) :=
    one_lt_log_natAbs_discr_of_one_lt_finrank hdeg
  have hL₀_le : L₀ ≤ 7 * Real.log ((NumberField.discr L).natAbs : ℝ) :=
    logConductorHeight_one_zero_le_seven_mul_log_discr hdeg
  have hfin_L_le : (Module.finrank ℚ L : ℝ) ≤ L₀ := by
    have hD : 0 ≤ Real.log (analyticConductor (1 : PrimitiveRayClassCharacter L)) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos _))
    have hlog4 : 1 < Real.log 4 := one_lt_log_four
    have hn : (0 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
    dsimp only [L₀]
    rw [logConductorHeight_def, abs_zero, zero_add]
    nlinarith
  have hcard_gal : (Nat.card (L ≃ₐ[E] L) : ℝ) = (Module.finrank E L : ℝ) := by
    exact_mod_cast IsGalois.card_aut_eq_finrank E L
  have htower : (Module.finrank ℚ E : ℝ) * (Module.finrank E L : ℝ) =
      (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast Module.finrank_mul_finrank ℚ E L
  have hcard_le_L₀ : (Nat.card (L ≃ₐ[E] L) : ℝ) ≤ L₀ := by
    have hE1 : (1 : ℝ) ≤ (Module.finrank ℚ E : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
    have hEL0 : (0 : ℝ) ≤ (Module.finrank E L : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Weighted sum of smoothed explicit formulas over `χ : Gal(L / E) →* ℂˣ`.
  set S_deg1 : ℂ := ∑ A ∈ degOneBox E M,
    (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
      heckeVonMangoldt (primitiveArtinCharacter E L χ) A) *
      (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ)
  set S_rest : ℂ := ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
    ∑ A ∈ nonDegOneBox E M,
      heckeVonMangoldt (primitiveArtinCharacter E L χ) A *
        (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ)
  set S_main : ℂ := 1 - ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
    ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
      pairKernel ω₁ 4 4 m₂ ρ
  have hmain_eq : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
      ((@ite ℂ (primitiveArtinCharacter E L χ = 1) (Classical.propDecidable _) 1 0) -
        ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
          pairKernel ω₁ 4 4 m₂ ρ)) = S_main := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    have h1 : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
        @ite ℂ (primitiveArtinCharacter E L χ = 1) (Classical.propDecidable _) 1 0) =
        ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, if χ = 1 then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      by_cases hχ : χ = 1
      · subst hχ
        simp [primitiveArtinCharacter_one]
      · have hne : primitiveArtinCharacter E L χ ≠ 1 :=
          mt (primitiveArtinCharacter_eq_one_iff (K := E) (L := L)).mp hχ
        simp [hχ, hne]
    rw [h1, Finset.sum_ite_eq' Finset.univ (1 : (L ≃ₐ[E] L) →* ℂˣ)]
    simp
  have hprime_eq : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
      ∑' A : (Ideal (𝓞 E))⁰, heckeVonMangoldt (primitiveArtinCharacter E L χ) A *
        (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ)) =
      S_deg1 + S_rest := by
    have h1 : ∀ χ : (L ≃ₐ[E] L) →* ℂˣ,
        (∑' A : (Ideal (𝓞 E))⁰, heckeVonMangoldt (primitiveArtinCharacter E L χ) A *
          (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ)) =
        (∑ A ∈ degOneBox E M, heckeVonMangoldt (primitiveArtinCharacter E L χ) A *
          (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ)) +
        (∑ A ∈ nonDegOneBox E M, heckeVonMangoldt (primitiveArtinCharacter E L χ) A *
          (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ)) := fun χ ↦ by
      rw [tsum_heckeVonMangoldt_mul_pairWeight_eq_sum_normBox _ hω₁_pos m₂]
      exact sum_normBox_eq_degOne_add_nonDegOne _
    simp_rw [h1, mul_add, Finset.sum_add_distrib]
    congr 1
    dsimp only [S_deg1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ ↦ by ring
  have herr_exp : ‖(S_deg1 + S_rest) - S_main‖ ≤
      (1 / 100 : ℝ) * Real.exp (-60000025 * L₀) := by
    rw [← hprime_eq, ← hmain_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
          ((((χ σ)⁻¹ : ℂˣ) : ℂ) *
            ∑' A : (Ideal (𝓞 E))⁰, heckeVonMangoldt (primitiveArtinCharacter E L χ) A *
              (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ) -
           (((χ σ)⁻¹ : ℂˣ) : ℂ) *
            ((@ite ℂ (primitiveArtinCharacter E L χ = 1) (Classical.propDecidable _) 1 0) -
              ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
                pairKernel ω₁ 4 4 m₂ ρ))‖
        ≤ ∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
            ‖(∑' A : (Ideal (𝓞 E))⁰, heckeVonMangoldt (primitiveArtinCharacter E L χ) A *
                (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ)) -
              ((@ite ℂ (primitiveArtinCharacter E L χ = 1) (Classical.propDecidable _) 1 0) -
                ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
                  pairKernel ω₁ 4 4 m₂ ρ)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
          rw [← mul_sub, norm_mul, norm_inv_monoidHom_apply_eq_one, one_mul]
      _ ≤ ∑ _ : (L ≃ₐ[E] L) →* ℂˣ,
            (4402 * L₀ * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) := by
          refine Finset.sum_le_sum fun χ _ ↦ ?_
          have hsf := smoothedExplicitFormula (primitiveArtinCharacter E L χ)
            hω₁_pos (by norm_num : (0 : ℝ) < 4) (by decide : 4 ≤ 4) hm₂_pos
          have hXeq : ((4 : ℕ) : ℝ) * ω₁ + (m₂ : ℝ) * 4 = X := by dsimp only [X]; push_cast; ring
          rw [hXeq] at hsf
          refine hsf.trans ?_
          have hLχ : logConductorHeight (primitiveArtinCharacter E L χ) 0 ≤ L₀ :=
            logConductorHeight_primitiveArtinCharacter_le χ 0
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLχ (by norm_num))
              (by positivity)) (Real.exp_pos _).le
      _ = (Nat.card (L ≃ₐ[E] L) : ℝ) *
            (4402 * L₀ * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          simpa using sum_one_monoidHom_eq_card (E := E) (L := L)
      _ ≤ L₀ * (4402 * L₀ * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)) :=
          mul_le_mul_of_nonneg_right hcard_le_L₀ (by positivity)
      _ ≤ (1 / 100 : ℝ) * Real.exp (-60000025 * L₀) := explicit_err_bound hL₀
  have herr_rest : ‖S_rest‖ ≤ (1 / 100 : ℝ) * Real.exp (-60000025 * L₀) := by
    calc ‖S_rest‖
        ≤ ∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
            ‖∑ A ∈ nonDegOneBox E M,
              heckeVonMangoldt (primitiveArtinCharacter E L χ) A *
                (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
          rw [norm_mul, norm_inv_monoidHom_apply_eq_one, one_mul]
      _ ≤ ∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
            (30 * (Module.finrank ℚ E : ℝ) * (X / ω₁) * Real.exp (-X / 4)) := by
          refine Finset.sum_le_sum fun χ _ ↦ ?_
          refine (norm_sum_le _ _).trans ?_
          have heq : (∑ A ∈ nonDegOneBox E M,
              ‖heckeVonMangoldt (primitiveArtinCharacter E L χ) A *
                (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ)‖) =
              ∑ A ∈ nonDegOneBox E M,
                ‖heckeVonMangoldt (primitiveArtinCharacter E L χ) A‖ *
                  pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) := by
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (pairWeight_nonneg hω₁_pos (by norm_num) 4 m₂ _)]
          rw [heq]
          exact sum_nonDegOne_norm_heckeVonMangoldt_mul_pairWeight_le
            (primitiveArtinCharacter E L χ) hω₁_pos hm₂_pos
      _ = (Nat.card (L ≃ₐ[E] L) : ℝ) *
            (30 * (Module.finrank ℚ E : ℝ) * (X / ω₁) * Real.exp (-X / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          simpa using sum_one_monoidHom_eq_card (E := E) (L := L)
      _ = 30 * (Module.finrank ℚ L : ℝ) * (X / ω₁) * Real.exp (-X / 4) := by
          rw [hcard_gal]; linear_combination 30 * (X / ω₁) * Real.exp (-X / 4) * htower
      _ ≤ 30 * L₀ * (X / ω₁) * Real.exp (-X / 4) := by
          have hX_nn : 0 ≤ X / ω₁ := by dsimp only [X]; positivity
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfin_L_le (by norm_num)) hX_nn)
            (Real.exp_pos _).le
      _ ≤ (1 / 100 : ℝ) * Real.exp (-60000025 * L₀) := nonDegOne_err_bound hL₀
  have hmain_pos : (4 / 100 : ℝ) * Real.exp (-60000025 * L₀) < S_main.re :=
    zero_sum_gap_pos (E := E) (L := L) σ
  have hS_deg1_ne : S_deg1 ≠ 0 := by
    intro h0
    have hre1 : (S_main - (S_deg1 + S_rest)).re ≤ ‖(S_deg1 + S_rest) - S_main‖ := by
      rw [← norm_neg, neg_sub]
      exact Complex.re_le_norm _
    have hre2 : S_rest.re ≤ ‖S_rest‖ := Complex.re_le_norm S_rest
    rw [h0, zero_add] at hre1 herr_exp
    rw [Complex.sub_re] at hre1
    linarith [Real.exp_pos (-60000025 * L₀)]
  -- Extract a nonzero summand `A ∈ degOneBox E M`.
  obtain ⟨A, hA_mem, hA_nz⟩ : ∃ A ∈ degOneBox E M,
      (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
        heckeVonMangoldt (primitiveArtinCharacter E L χ) A) *
        (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hS_deg1_ne (Finset.sum_eq_zero hall)
  have hA_M : Ideal.absNorm (A : Ideal (𝓞 E)) ≤ M := (mem_degOneBox.mp hA_mem).1
  have hA_isPrime : (A : Ideal (𝓞 E)).IsPrime := (mem_degOneBox.mp hA_mem).2.1
  have hA_prime : (Ideal.absNorm (A : Ideal (𝓞 E))).Prime := (mem_degOneBox.mp hA_mem).2.2
  have hpw_nz : pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) ≠ 0 := by
    intro h0; exact hA_nz (by rw [h0, Complex.ofReal_zero, mul_zero])
  have hlog_ge_X : X ≤ Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) := by
    by_contra hlt
    have hnot : Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) ∉
        Icc ((4 : ℕ) * ω₁ + (m₂ : ℝ) * 4) (2 * (4 : ℕ) * ω₁ + 2 * (m₂ : ℝ) * 4) := by
      intro hm
      have hXeq : (4 : ℕ) * ω₁ + (m₂ : ℝ) * 4 = X := by dsimp only [X]; push_cast; ring
      rw [hXeq] at hm
      exact hlt hm.1
    exact hpw_nz (pairWeight_eq_zero_of_notMem hω₁_pos (by norm_num : (0 : ℝ) < 4) 4 m₂ hnot)
  -- Check `|d_L| < Ideal.absNorm A ≤ |d_L| ^ (10 ^ 25)`.
  have hD_pos : (0 : ℝ) < ((NumberField.discr L).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L))
  have hlogD_lt_X : Real.log ((NumberField.discr L).natAbs : ℝ) < X := by
    have hD_le_L₀ : Real.log ((NumberField.discr L).natAbs : ℝ) ≤ L₀ := by
      dsimp only [L₀]
      rw [logConductorHeight_def, abs_zero, zero_add, analyticConductor_one]
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hn : (0 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hX_ge : 4 * (10 : ℝ) ^ 23 * L₀ ≤ X := by
      dsimp only [X, ω₁]; linarith [Nat.cast_nonneg (α := ℝ) m₂]
    linarith
  have hgt_discr : (NumberField.discr L).natAbs < Ideal.absNorm (A : Ideal (𝓞 E)) := by
    have hNA_pos : (0 : ℝ) < (Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) :=
      Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
    have hlt_real : ((NumberField.discr L).natAbs : ℝ) <
        (Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) := by
      rw [← Real.exp_log hD_pos, ← Real.exp_log hNA_pos]
      exact Real.exp_lt_exp.mpr (lt_of_lt_of_le hlogD_lt_X hlog_ge_X)
    exact_mod_cast hlt_real
  have hle_pow : (Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ≤
      ((NumberField.discr L).natAbs : ℝ) ^ ((10 : ℝ) ^ 25) := by
    have hm₂_le : (m₂ : ℝ) ≤ 70000001 * L₀ := by
      have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 70000000 * L₀ by positivity)
      linarith
    have h2X_le : 2 * X ≤ (10 : ℝ) ^ 25 * Real.log ((NumberField.discr L).natAbs : ℝ) := by
      have hX_le : X ≤ 5 * (10 : ℝ) ^ 23 * L₀ := by dsimp only [X, ω₁]; linarith
      nlinarith
    calc (Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ)
        ≤ (M : ℝ) := Nat.cast_le.mpr hA_M
      _ ≤ Real.exp (2 * X) := Nat.floor_le (Real.exp_pos _).le
      _ ≤ Real.exp ((10 : ℝ) ^ 25 * Real.log ((NumberField.discr L).natAbs : ℝ)) :=
          Real.exp_le_exp.mpr h2X_le
      _ = ((NumberField.discr L).natAbs : ℝ) ^ ((10 : ℝ) ^ 25) := by
          rw [Real.rpow_def_of_pos hD_pos, mul_comm]
  -- Identify `𝔓` as unramified with Frobenius class `ConjClasses.mk σ`.
  let 𝔓 : HeightOneSpectrum (𝓞 E) := ⟨A.1, hA_isPrime, nonZeroDivisors.coe_ne_zero A⟩
  have : 𝔓.asIdeal.IsMaximal := 𝔓.isMaximal
  have hP_eq : (⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩ : (Ideal (𝓞 E))⁰) = A :=
    Subtype.ext rfl
  have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 E) Q :=
    fun Q _ _ ↦ isUnramifiedAt_of_prime_absNorm_gt_discr (𝔓 := 𝔓) hA_prime hgt_discr Q
  have hsum_nz : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
      heckeVonMangoldt (primitiveArtinCharacter E L χ) A) ≠ 0 :=
    left_ne_zero_of_mul hA_nz
  have hsum_eval : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
        heckeVonMangoldt (primitiveArtinCharacter E L χ) A) =
      (if (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out = σ then
        (Nat.card (L ≃ₐ[E] L) : ℂ) else 0) * (Real.log (Ideal.absNorm 𝔓.asIdeal) : ℂ) := by
    have hexp : Monoid.exponent (L ≃ₐ[E] L) ≠ 0 := Monoid.exponent_ne_zero_of_finite
    have : NeZero ((Monoid.exponent (L ≃ₐ[E] L) : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr hexp⟩
    calc ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
            heckeVonMangoldt (primitiveArtinCharacter E L χ) A
        = (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
            (χ (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out : ℂ)) *
            (Real.log (Ideal.absNorm 𝔓.asIdeal) : ℂ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [← hP_eq, heckeVonMangoldt_primitiveArtinCharacter_of_unramified χ 𝔓 hur]
          ring
      _ = (if (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out = σ then
            (Nat.card (L ≃ₐ[E] L) : ℂ) else 0) * (Real.log (Ideal.absNorm 𝔓.asIdeal) : ℂ) := by
          rw [CommGroup.sum_inv_mul_monoidHom_apply_eq_ite]
  have hout_eq : (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out = σ := by
    by_contra hne
    rw [hsum_eval] at hsum_nz
    simp only [hne, ↓reduceIte, zero_mul] at hsum_nz
    exact hsum_nz rfl
  have hartin : NumberField.artinSymbol (L := L) 𝔓.asIdeal hur = ConjClasses.mk σ := by
    rw [← hout_eq]
    exact (Quotient.out_eq _).symm
  refine ⟨𝔓, ?_, hA_prime, hgt_discr, hle_pow⟩
  exact (mem_frobeniusPrimeSet_iff_artinSymbol_eq hur (ConjClasses.mk σ)).mpr hartin

end AbelianCase

/-! ### 3. General Galois reduction in `Type 0` and universe lifting -/

section GeneralGalois

/-- **General Galois effective Chebotarev least-prime theorem** in `Type 0` for `[L : ℚ] > 1`. -/
theorem exists_galois_least_prime_zero (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (hdeg : 1 < Module.finrank ℚ L) (C : ConjClasses (L ≃ₐ[K] L)) :
    ∃ v : HeightOneSpectrum (𝓞 K),
      v ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C ∧
      Nat.Prime (Ideal.absNorm v.asIdeal) ∧
      (NumberField.discr L).natAbs < Ideal.absNorm v.asIdeal ∧
      (Ideal.absNorm v.asIdeal : ℝ) ≤
        ((NumberField.discr L).natAbs : ℝ) ^ ((10 : ℝ) ^ 25) := by
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  let E := IntermediateField.fixedField (Subgroup.zpowers σ)
  have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  have : IsMulCommutative (L ≃ₐ[E] L) := ⟨⟨AlgEquiv.fixedField_zpowers_mul_comm σ⟩⟩
  have : IsAbelianGalois E L := {}
  obtain ⟨P, hP_mem, hP_prime, hP_gt, hP_le⟩ :=
    exists_abelian_least_prime (↥E) L hdeg σ.toFixedFieldAlgEquiv
  let p : HeightOneSpectrum (𝓞 K) := P.under (𝓞 K)
  have hdeg1 : P.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    by_contra hne
    have hgt1 : 1 < P.asIdeal.inertiaDeg (𝓞 K) := by
      have hpos : 0 < P.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos (R := 𝓞 K) (q := P.asIdeal)
      omega
    have hhi : P ∈ TauCeti.higherDegreePrimes (↥E) :=
      TauCeti.mem_higherDegreePrimes_of_one_lt_inertiaDeg (K := K) hgt1
    exact (TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.mp hhi) hP_prime
  have hnorm_eq : Ideal.absNorm P.asIdeal = Ideal.absNorm p.asIdeal :=
    HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one hdeg1
  have hp_prime : Nat.Prime (Ideal.absNorm p.asIdeal) := hnorm_eq ▸ hP_prime
  have hp_gt : (NumberField.discr L).natAbs < Ideal.absNorm p.asIdeal := hnorm_eq ▸ hP_gt
  have hp_le : (Ideal.absNorm p.asIdeal : ℝ) ≤
      ((NumberField.discr L).natAbs : ℝ) ^ ((10 : ℝ) ^ 25) := hnorm_eq ▸ hP_le
  have hnot_ram : p ∉ NumberField.Chebotarev.ramifiedPrimes K L := by
    rw [mem_ramifiedPrimes_iff, not_not]
    intro Q _ _
    exact isUnramifiedAt_of_prime_absNorm_gt_discr hp_prime hp_gt Q
  have hp_mem : p ∈ NumberField.Chebotarev.frobeniusPrimeSet K L (ConjClasses.mk σ) :=
    (inertiaDeg_eq_one_iff_under_mem_frobeniusPrimeSet σ hP_mem hnot_ram).mp hdeg1
  exact ⟨p, hp_mem, hp_prime, hp_gt, hp_le⟩

/-- Transport `IsArithFrobAt` along compatible ring isomorphisms of number fields. -/
private theorem isArithFrobAt_comap_ringEquiv
    {K₀ L₀ K L : Type*} [Field K₀] [Field L₀] [Field K] [Field L]
    [Algebra K₀ L₀] [Algebra K L]
    (eK : K₀ ≃+* K) (eL : L₀ ≃+* L)
    (hcomp : ∀ x : K₀, eL (algebraMap K₀ L₀ x) = algebraMap K L (eK x))
    {σ : L ≃ₐ[K] L} {σ₀ : L₀ ≃ₐ[K₀] L₀}
    (hσ : ∀ y : L₀, σ (eL y) = eL (σ₀ y))
    {Q₀ : Ideal (𝓞 L₀)}
    (hFrob : IsArithFrobAt (𝓞 K₀) σ₀ Q₀) :
    IsArithFrobAt (𝓞 K) σ (Q₀.comap (RingOfIntegers.mapRingEquiv eL.symm)) := by
  set eOK : 𝓞 K₀ ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv eK
  set eOL : 𝓞 L₀ ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv eL
  set Q : Ideal (𝓞 L) := Q₀.comap (RingOfIntegers.mapRingEquiv eL.symm)
  have hcompO : ∀ x : 𝓞 K₀, eOL (algebraMap (𝓞 K₀) (𝓞 L₀) x) = algebraMap (𝓞 K) (𝓞 L) (eOK x) :=
    fun x ↦ Subtype.ext (hcomp x.1)
  have hunder : Q.under (𝓞 K) = (Q₀.under (𝓞 K₀)).comap eOK.symm := by
    ext x
    simp only [Ideal.mem_comap, Q]
    have h1 : (RingOfIntegers.mapRingEquiv eL.symm) (algebraMap (𝓞 K) (𝓞 L) x) =
        algebraMap (𝓞 K₀) (𝓞 L₀) (eOK.symm x) := by
      apply eOL.injective
      rw [hcompO]
      have hsymL : eOL (RingOfIntegers.mapRingEquiv eL.symm (algebraMap (𝓞 K) (𝓞 L) x)) =
          algebraMap (𝓞 K) (𝓞 L) x := by
        rw [← RingOfIntegers.mapRingEquiv_symm]; exact eOL.apply_symm_apply _
      have hsymK : eOK (eOK.symm x) = x := eOK.apply_symm_apply x
      rw [hsymL, hsymK]
    simp only [h1]
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Nat.card (𝓞 K₀ ⧸ Q₀.under (𝓞 K₀)) := by
    rw [hunder]
    exact Nat.card_congr
      (Ideal.quotientEquiv _ _ eOK.symm
        (Ideal.map_comap_eq_self_of_equiv eOK.symm (Q₀.under (𝓞 K₀))).symm).toEquiv
  have hact : ∀ y : 𝓞 L, RingOfIntegers.mapRingEquiv eL.symm (σ • y) =
      σ₀ • RingOfIntegers.mapRingEquiv eL.symm y := fun y ↦ by
    apply Subtype.ext
    change eL.symm (σ y.1) = σ₀ (eL.symm y.1)
    apply eL.injective
    rw [eL.apply_symm_apply, ← hσ, eL.apply_symm_apply]
  intro y
  change (RingOfIntegers.mapRingEquiv eL.symm) (σ • y - y ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) ∈ Q₀
  rw [map_sub, map_pow, hact, hcard]
  exact hFrob (RingOfIntegers.mapRingEquiv eL.symm y)

/-- Base case `[L : ℚ] = 1` in arbitrary universes `{u, v}`. -/
private theorem exists_least_prime_finrank_one.{u, v}
    (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hdeg1 : Module.finrank ℚ L = 1)
    (C : ConjClasses (L ≃ₐ[K] L)) :
    ∃ v ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C,
      Nat.Prime (Ideal.absNorm v.asIdeal) ∧
      (Ideal.absNorm v.asIdeal : ℝ) ≤ 2 * ((NumberField.discr L).natAbs : ℝ) ^ ((10 : ℝ) ^ 25) := by
  have hmul := Module.finrank_mul_finrank ℚ K L
  have hKpos := Module.finrank_pos (R := ℚ) (M := K)
  have hKLpos := Module.finrank_pos (R := K) (M := L)
  have hK1 : Module.finrank ℚ K = 1 := by nlinarith
  have hKL1 : Module.finrank K L = 1 := by nlinarith
  have hsurjK : Function.Surjective (Algebra.ofId ℚ K) := by
    have hinj : Function.Injective (Algebra.linearMap ℚ K) := (algebraMap ℚ K).injective
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_self, hK1])).mp hinj
  have hsurjL : Function.Surjective (Algebra.ofId ℚ L) := by
    have hinj : Function.Injective (Algebra.linearMap ℚ L) := (algebraMap ℚ L).injective
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_self, hdeg1])).mp hinj
  let eK : ℚ ≃+* K := (AlgEquiv.ofBijective (Algebra.ofId ℚ K)
    ⟨(algebraMap ℚ K).injective, hsurjK⟩).toRingEquiv
  let eL : ℚ ≃+* L := (AlgEquiv.ofBijective (Algebra.ofId ℚ L)
    ⟨(algebraMap ℚ L).injective, hsurjL⟩).toRingEquiv
  have hdiscrL : (NumberField.discr L).natAbs = 1 := by
    rw [NumberField.discr_eq_discr_of_ringEquiv L eL.symm, NumberField.discr_rat]; decide
  obtain ⟨v₀, hv₀⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  set eOK : 𝓞 K ≃+* 𝓞 ℚ := RingOfIntegers.mapRingEquiv eK.symm
  have hv_prime : (v₀.asIdeal.comap eOK).IsPrime :=
    Ideal.comap_isPrime eOK v₀.asIdeal
  have hv_ne : v₀.asIdeal.comap eOK ≠ ⊥ := by
    intro hbot
    have hmap : v₀.asIdeal = ⊥ := by
      have := congrArg (Ideal.map eOK) hbot
      rwa [Ideal.map_comap_eq_self_of_equiv eOK v₀.asIdeal, Ideal.map_bot] at this
    exact v₀.ne_bot hmap
  let v : HeightOneSpectrum (𝓞 K) := ⟨v₀.asIdeal.comap eOK, hv_prime, hv_ne⟩
  have hv_norm : Ideal.absNorm v.asIdeal = 2 := by
    change Ideal.absNorm (v₀.asIdeal.comap eOK) = 2
    rw [Ideal.absNorm_comap_of_ringEquiv eOK v₀.asIdeal, hv₀]
  have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q := fun Q _ _ ↦
    isUnramifiedAt_of_prime_absNorm_gt_discr (hv_norm ▸ Nat.prime_two) (by omega) Q
  have hsub : Subsingleton (ConjClasses (L ≃ₐ[K] L)) := by
    have hcard : Nat.card (L ≃ₐ[K] L) = 1 := by
      rw [IsGalois.card_aut_eq_finrank K L, hKL1]
    have hsubG : Subsingleton (L ≃ₐ[K] L) :=
      Finite.card_le_one_iff_subsingleton.mp (by rw [hcard])
    exact ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective a
      obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective b
      rw [Subsingleton.elim x y]⟩
  refine ⟨v, (mem_frobeniusPrimeSet_iff_artinSymbol_eq hur C).mpr (Subsingleton.elim _ _),
    hv_norm ▸ Nat.prime_two, ?_⟩
  rw [hv_norm, hdiscrL]
  norm_num

/-- **Effective Chebotarev least-prime theorem** (Lagarias–Montgomery–Odlyzko 1979), pure proof in
standard Lean axioms in full universe generality `{u, v}` with explicit absolute exponent `A =
10 ^ 25`. -/
theorem lagariasMontgomeryOdlyzko_least_prime_proved.{u, v} :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L]
        [Algebra K L] [IsGalois K L] (C : ConjClasses (L ≃ₐ[K] L)),
        ∃ v ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C,
          Nat.Prime (Ideal.absNorm v.asIdeal) ∧
          (Ideal.absNorm v.asIdeal : ℝ) ≤ 2 * ((NumberField.discr L).natAbs : ℝ) ^ A := by
  refine ⟨(10 : ℝ) ^ 25, by positivity, fun K L _ _ _ _ _ _ C ↦ ?_⟩
  have hLpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  by_cases hdeg1 : Module.finrank ℚ L = 1
  · exact exists_least_prime_finrank_one K L hdeg1 C
  · have hdeg : 1 < Module.finrank ℚ L := by omega
    -- Shrink `K` and `L` to `Type 0`.
    let _ : Small.{0} K := small_of_injective (Module.finBasis ℚ K).equivFun.injective
    let _ : Small.{0} L := small_of_injective (Module.finBasis ℚ L).equivFun.injective
    let eK : Shrink.{0} K ≃+* K := Shrink.ringEquiv K
    let eL : Shrink.{0} L ≃+* L := Shrink.ringEquiv L
    let eK_alg : Shrink.{0} K ≃ₐ[ℚ] K :=
      AlgEquiv.ofRingEquiv (f := eK) fun q ↦ by simp
    let eL_alg : Shrink.{0} L ≃ₐ[ℚ] L :=
      AlgEquiv.ofRingEquiv (f := eL) fun q ↦ by simp
    have _ : CharZero (Shrink.{0} K) := charZero_of_inj_zero fun n hn ↦
      Nat.cast_eq_zero.mp (by rw [← map_natCast eK, hn, map_zero])
    have _ : CharZero (Shrink.{0} L) := charZero_of_inj_zero fun n hn ↦
      Nat.cast_eq_zero.mp (by rw [← map_natCast eL, hn, map_zero])
    have _ : FiniteDimensional ℚ (Shrink.{0} K) :=
      Module.Finite.equiv eK_alg.toLinearEquiv.symm
    have _ : FiniteDimensional ℚ (Shrink.{0} L) :=
      Module.Finite.equiv eL_alg.toLinearEquiv.symm
    have _ : NumberField (Shrink.{0} K) := {}
    have _ : NumberField (Shrink.{0} L) := {}
    let _ : Algebra (Shrink.{0} K) (Shrink.{0} L) :=
      ((eL.symm.toRingHom.comp (algebraMap K L)).comp eK.toRingHom).toAlgebra
    have hcomp : ∀ x : Shrink.{0} K,
        eL (algebraMap (Shrink.{0} K) (Shrink.{0} L) x) = algebraMap K L (eK x) := fun x ↦ by
      change eL (eL.symm (algebraMap K L (eK x))) = algebraMap K L (eK x)
      exact eL.apply_symm_apply _
    have hcomp_hom :
        (algebraMap (Shrink.{0} K) (Shrink.{0} L)).comp (eK.symm : K →+* Shrink.{0} K) =
          (eL.symm : L →+* Shrink.{0} L).comp (algebraMap K L) :=
      RingHom.ext fun x ↦ by
        change eL.symm (algebraMap K L (eK (eK.symm x))) = eL.symm (algebraMap K L x)
        rw [eK.apply_symm_apply]
    have _ : IsGalois (Shrink.{0} K) (Shrink.{0} L) := IsGalois.of_equiv_equiv hcomp_hom
    have hdeg0 : 1 < Module.finrank ℚ (Shrink.{0} L) := by
      rwa [eL_alg.toLinearEquiv.finrank_eq]
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    let σ₀ : Shrink.{0} L ≃ₐ[Shrink.{0} K] Shrink.{0} L :=
      AlgEquiv.ofRingEquiv (f := (eL.trans σ.toRingEquiv).trans eL.symm) fun x ↦ by
        change eL.symm (σ (eL (eL.symm (algebraMap K L (eK x))))) =
          eL.symm (algebraMap K L (eK x))
        rw [eL.apply_symm_apply, σ.commutes]
    have hσ_eq : ∀ y : Shrink.{0} L, σ (eL y) = eL (σ₀ y) := fun y ↦ by
      change σ (eL y) = eL (eL.symm (σ (eL y)))
      exact (eL.apply_symm_apply _).symm
    obtain ⟨v₀, hv₀_mem, hv₀_prime, hv₀_gt, hv₀_le⟩ :=
      exists_galois_least_prime_zero (Shrink.{0} K) (Shrink.{0} L) hdeg0 (ConjClasses.mk σ₀)
    obtain ⟨Q₀, hQ₀_frob⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv₀_mem
    -- Pull `v₀` and `Q₀` back to `𝓞 K` and `𝓞 L`.
    set eOK_inv : 𝓞 K ≃+* 𝓞 (Shrink.{0} K) := RingOfIntegers.mapRingEquiv eK.symm
    set eOL_inv : 𝓞 L ≃+* 𝓞 (Shrink.{0} L) := RingOfIntegers.mapRingEquiv eL.symm
    have hv_isPrime : (v₀.asIdeal.comap eOK_inv).IsPrime :=
      Ideal.comap_isPrime eOK_inv v₀.asIdeal
    have hv_ne : v₀.asIdeal.comap eOK_inv ≠ ⊥ := by
      intro hbot
      have hmap : v₀.asIdeal = ⊥ := by
        have := congrArg (Ideal.map eOK_inv) hbot
        rwa [Ideal.map_comap_eq_self_of_equiv eOK_inv v₀.asIdeal, Ideal.map_bot] at this
      exact v₀.ne_bot hmap
    let v : HeightOneSpectrum (𝓞 K) := ⟨v₀.asIdeal.comap eOK_inv, hv_isPrime, hv_ne⟩
    have hv_norm : Ideal.absNorm v.asIdeal = Ideal.absNorm v₀.asIdeal := by
      change Ideal.absNorm (v₀.asIdeal.comap eOK_inv) = Ideal.absNorm v₀.asIdeal
      exact Ideal.absNorm_comap_of_ringEquiv eOK_inv v₀.asIdeal
    have hdiscr_eq : NumberField.discr L = NumberField.discr (Shrink.{0} L) :=
      NumberField.discr_eq_discr_of_ringEquiv L eL.symm
    have hv_prime : Nat.Prime (Ideal.absNorm v.asIdeal) := hv_norm ▸ hv₀_prime
    have hv_gt : (NumberField.discr L).natAbs < Ideal.absNorm v.asIdeal := by
      rw [hdiscr_eq, hv_norm]; exact hv₀_gt
    have hv_le : (Ideal.absNorm v.asIdeal : ℝ) ≤
        2 * ((NumberField.discr L).natAbs : ℝ) ^ ((10 : ℝ) ^ 25) := by
      rw [hdiscr_eq, hv_norm]
      have hnn : (0 : ℝ) ≤ ((NumberField.discr (Shrink.{0} L)).natAbs : ℝ) ^ ((10 : ℝ) ^ 25) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      linarith
    have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q :=
      fun Q _ _ ↦ isUnramifiedAt_of_prime_absNorm_gt_discr hv_prime hv_gt Q
    set Q : Ideal (𝓞 L) := Q₀.1.comap eOL_inv
    have : Q.IsPrime := Ideal.comap_isPrime eOL_inv Q₀.1
    have : Q.LiesOver v.asIdeal := by
      refine ⟨?_⟩
      ext x
      simp only [Ideal.mem_comap, Q, v]
      have hcomm : eOL_inv (algebraMap (𝓞 K) (𝓞 L) x) =
          algebraMap (𝓞 (Shrink.{0} K)) (𝓞 (Shrink.{0} L)) (eOK_inv x) := by
        apply Subtype.ext
        change eL.symm (algebraMap K L x.1) =
          algebraMap (Shrink.{0} K) (Shrink.{0} L) (eK.symm x.1)
        exact (RingHom.congr_fun hcomp_hom x.1).symm
      rw [hcomm, ← Ideal.mem_under (A := 𝓞 (Shrink.{0} K)),
        ← Q₀.2.2.over]
    have hFrobQ : IsArithFrobAt (𝓞 K) σ Q :=
      isArithFrobAt_comap_ringEquiv eK eL hcomp hσ_eq hQ₀_frob
    have hv_mem : v ∈ NumberField.Chebotarev.frobeniusPrimeSet K L (ConjClasses.mk σ) :=
      mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur Q hFrobQ
    exact ⟨v, hv_mem, hv_prime, hv_le⟩

end GeneralGalois

end NumberField.Chebotarev

end
