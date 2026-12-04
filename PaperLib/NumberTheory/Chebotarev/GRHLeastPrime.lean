/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Chebotarev.GRHExplicitFormula
public import PaperLib.NumberTheory.RiemannHypothesis.Dedekind
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet

import Mathlib.Algebra.Field.Shrink
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.Chebotarev.FixedField.FiberCount
import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Orthogonality
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Conditional Chebotarev Least-Prime Theorem under GRH

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
the conditional Lagarias–Odlyzko $O((\log |d_L|)^2)$ effective Chebotarev least-prime bound
assuming the Generalized Riemann Hypothesis (`NumberField.RiemannHypothesis L`) for the Dedekind
zeta function of the Galois closure `L`.

## Main declarations

- `NumberField.Chebotarev.lagariasOdlyzko_grh_least_prime_of_one_lt_finrank`
- `NumberField.Chebotarev.lagariasOdlyzko_grh_least_prime`
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Metric NumberField
open NumberField.InfinitePlace Set Topology TauCeti.ClassFieldTheory TauCeti.LFunctions
open scoped ComplexConjugate nonZeroDivisors NumberField

namespace NumberField.Chebotarev

section Helpers

private theorem rationalPrimeBelow_eq_absNorm_of_prime {K : Type*} [Field K] [NumberField K]
    {𝔭 : HeightOneSpectrum (𝓞 K)} (hp : (Ideal.absNorm 𝔭.asIdeal).Prime) :
    TauCeti.rationalPrimeBelow 𝔭 = Ideal.absNorm 𝔭.asIdeal := by
  have hnot := mt TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.mp (not_not.mpr hp)
  have hpos := Ideal.inertiaDeg_pos 𝔭.asIdeal ℤ
  rw [TauCeti.mem_higherDegreePrimes] at hnot
  rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow, show Ideal.inertiaDeg 𝔭.asIdeal ℤ = 1 by omega,
    pow_one]

private theorem isUnramifiedAt_of_prime_absNorm_not_dvd_discr
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {𝔓 : HeightOneSpectrum (𝓞 K)} (hp : (Ideal.absNorm 𝔓.asIdeal).Prime)
    (hndvd_nat : ¬ (Ideal.absNorm 𝔓.asIdeal ∣ (NumberField.discr L).natAbs))
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) Q := by
  have hndvd : ¬ ((TauCeti.rationalPrimeBelow 𝔓 : ℤ) ∣ NumberField.discr L) := fun hd ↦ by
    rw [rationalPrimeBelow_eq_absNorm_of_prime hp] at hd; exact hndvd_nat (Int.natCast_dvd.mp hd)
  have hur_in := (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L)
    (Nat.prime_iff_prime_int.mp (TauCeti.prime_rationalPrimeBelow 𝔓))).mp hndvd
  have : Q.LiesOver (Ideal.span {(TauCeti.rationalPrimeBelow 𝔓 : ℤ)}) := ⟨by
    rw [← TauCeti.under_eq_span_rationalPrimeBelow 𝔓, ← Ideal.under_under (B := 𝓞 K) Q,
      Ideal.LiesOver.over (p := 𝔓.asIdeal) (P := Q)]⟩
  have : Algebra.IsUnramifiedAt ℤ Q :=
    TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn (S := 𝓞 L) hur_in Q
  exact Algebra.IsUnramifiedAt.of_restrictScalars ℤ Q

private theorem norm_inv_monoidHom_apply_eq_one {G : Type*} [Group G] [Finite G]
    (χ : G →* ℂˣ) (g : G) : ‖(((χ g)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  have hpos : 0 < orderOf g⁻¹ := (isOfFinOrder_of_finite g⁻¹).orderOf_pos
  have h1 : ((χ g⁻¹ : ℂ) ^ orderOf g⁻¹) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  rw [← map_inv]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp (by rw [← norm_pow, h1, norm_one])

open scoped IsMulCommutative in
private theorem card_monoidHom_eq_card {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L] :
    (Nat.card ((L ≃ₐ[E] L) →* ℂˣ) : ℝ) = (Nat.card (L ≃ₐ[E] L) : ℝ) := by
  classical
  have : NeZero ((Monoid.exponent (L ≃ₐ[E] L) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have h := CommGroup.sum_inv_mul_monoidHom_apply_eq_ite (G := L ≃ₐ[E] L) (M := ℂ) 1 1
  simp only [map_one, inv_one, Units.val_one, mul_one, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at h
  simpa using congrArg Complex.re h

private theorem sum_ramDegOneBox_le {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] (M : ℕ) :
    ∑ A ∈ (degOneBox E M).filter (fun A : (Ideal (𝓞 E))⁰ ↦
        Ideal.absNorm (A : Ideal (𝓞 E)) ∣ (NumberField.discr L).natAbs),
        Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) ≤
      (Module.finrank ℚ E : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  classical
  set D := (NumberField.discr L).natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)
  set R_box := (degOneBox E M).filter fun A : (Ideal (𝓞 E))⁰ ↦ Ideal.absNorm A.1 ∣ D
  let mkP : {A : (Ideal (𝓞 E))⁰ // A ∈ R_box} → HeightOneSpectrum (𝓞 E) := fun A ↦
    ⟨A.1.1, (mem_degOneBox.mp (Finset.mem_filter.mp A.2).1).2.1, nonZeroDivisors.coe_ne_zero A.1⟩
  set P_ram : Finset (HeightOneSpectrum (𝓞 E)) := R_box.attach.image mkP
  have hP_prime : ∀ 𝔭 ∈ P_ram, (Ideal.absNorm 𝔭.asIdeal).Prime := fun 𝔭 h𝔭 ↦ by
    obtain ⟨⟨A, hA⟩, _, rfl⟩ := Finset.mem_image.mp h𝔭
    exact (mem_degOneBox.mp (Finset.mem_filter.mp hA).1).2.2
  have hmaps : ∀ 𝔭 ∈ P_ram, TauCeti.rationalPrimeBelow 𝔭 ∈ D.primeFactors := fun 𝔭 h𝔭 ↦ by
    obtain ⟨⟨A, hA⟩, _, rfl⟩ := Finset.mem_image.mp h𝔭
    have hp := hP_prime _ h𝔭; rw [rationalPrimeBelow_eq_absNorm_of_prime hp]
    exact Nat.mem_primeFactors.mpr ⟨hp, (Finset.mem_filter.mp hA).2, hD_pos.ne'⟩
  rw [← Finset.sum_attach R_box,
    (Finset.sum_image (f := fun 𝔭 ↦ Real.log (Ideal.absNorm 𝔭.asIdeal)) (g := mkP)
      fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (congrArg HeightOneSpectrum.asIdeal h))).symm]
  have hlog_prod : ∑ p ∈ D.primeFactors, Real.log (p : ℝ) ≤ Real.log (D : ℝ) := by
    rw [← Real.log_prod (s := D.primeFactors) (f := fun p : ℕ ↦ (p : ℝ))
      fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero]
    exact Real.log_le_log
      (Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos)
      (by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hD_pos (Nat.prod_primeFactors_dvd D))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog_prod (Nat.cast_nonneg _))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rw [Finset.sum_congr rfl fun 𝔭 h𝔭 ↦ by
      obtain ⟨h𝔭m, hqp⟩ := Finset.mem_filter.mp h𝔭
      rw [← rationalPrimeBelow_eq_absNorm_of_prime (hP_prime 𝔭 h𝔭m), hqp],
    Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (TauCeti.card_filter_rationalPrimeBelow_le_finrank P_ram p))
    (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.mem_primeFactors.mp hp).1.pos))

private theorem zero_sum_grh_norm_le {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (hGRH : NumberField.RiemannHypothesis L) (σ : L ≃ₐ[E] L) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
        ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
          chebShiftedKernel t₀ ρ‖ ≤
      38400 * logConductorHeight (1 : PrimitiveRayClassCharacter L) 0 * Real.exp (-t₀ / 2) := by
  classical
  set L₀ := logConductorHeight (1 : PrimitiveRayClassCharacter L) 0
  set Z : ℂ → ℂ := fun ρ ↦ (∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
    (((χ σ)⁻¹ : ℂˣ) : ℂ) * (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ)) *
    chebShiftedKernel t₀ ρ
  have hswap : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
        ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
          chebShiftedKernel t₀ ρ) = ∑' ρ : ℂ, Z ρ := by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun χ _ ↦ ((summable_norm_heckeZeroMult_mul_chebShiftedKernel
      (primitiveArtinCharacter E L χ) ht₀).of_norm).mul_left _]
    exact tsum_congr fun ρ ↦ by
      dsimp only [Z]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hZ_norm : ∀ ρ : ℂ, ‖Z ρ‖ ≤ 256 * Real.exp (-t₀ / 2) *
      ((heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) / (1 + (0 - ρ.im) ^ 2)) := by
    intro ρ; by_cases hzm : heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ = 0
    · have hzero : ∀ χ : (L ≃ₐ[E] L) →* ℂˣ,
          heckeZeroMult (primitiveArtinCharacter E L χ) ρ = 0 := fun χ ↦
        Finset.sum_eq_zero_iff.mp ((heckeZeroMult_one_eq_sum_primitiveArtinCharacter
          (E := E) (L := L) ρ).symm.trans hzm) χ (Finset.mem_univ χ)
      dsimp only [Z]; simp_rw [hzero]; rw [hzm]; simp
    · have hsum_char : ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
            (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ)‖ ≤
          (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) := by
        refine (norm_sum_le _ _).trans_eq ?_
        rw [heckeZeroMult_one_eq_sum_primitiveArtinCharacter (E := E) (L := L) ρ, Nat.cast_sum]
        exact Finset.sum_congr rfl fun χ _ ↦ by
          rw [norm_mul, norm_inv_monoidHom_apply_eq_one, one_mul, Complex.norm_natCast]
      have hre_half : ρ.re = 1 / 2 := by_contra fun hne ↦
        hzm (heckeZeroMult_one_eq_zero_of_ne_half_of_riemannHypothesis hGRH hne)
      have hρ_ne1 : ρ ≠ 1 := fun h ↦ by simp [h] at hre_half
      have hnorm_sq : ‖1 - ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [hre_half]; ring
      have hdiv4 : (2 / ‖1 - ρ‖) ^ 4 ≤ 256 / (1 + (0 - ρ.im) ^ 2) := by
        have h16 : 1 + ρ.im ^ 2 ≤ 16 * ‖1 - ρ‖ ^ 4 := by
          nlinarith [hnorm_sq, sq_nonneg ρ.im, show ‖1 - ρ‖ ^ 4 = (‖1 - ρ‖ ^ 2) ^ 2 by ring]
        rw [show (0 - ρ.im) ^ 2 = ρ.im ^ 2 by ring, div_pow,
          div_le_div_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne1.symm)) 4)
            (by positivity)]; nlinarith
      have hkern : ‖chebShiftedKernel t₀ ρ‖ ≤ 256 * Real.exp (-t₀ / 2) / (1 + (0 - ρ.im) ^ 2) :=
        ((norm_chebShiftedKernel_le_near t₀ (by linarith : ρ.re ≤ 1) hρ_ne1).trans
          (mul_le_mul (Real.exp_le_exp.mpr (show -((t₀ + 4) * (1 - ρ.re)) ≤ -t₀ / 2 by
              rw [hre_half]; linarith))
            hdiv4 (by positivity) (Real.exp_pos _).le)).trans_eq (by ring)
      dsimp only [Z]; rw [norm_mul]
      exact (mul_le_mul hsum_char hkern (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hdom : Summable fun ρ : ℂ ↦ 256 * Real.exp (-t₀ / 2) *
      ((heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) / (1 + (0 - ρ.im) ^ 2)) :=
    (summable_heckeZeroMult_div_one_add_sq _ 0).mul_left _
  have hZ_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hZ_norm hdom
  rw [hswap]
  calc ‖∑' ρ : ℂ, Z ρ‖ ≤ ∑' ρ : ℂ, ‖Z ρ‖ := norm_tsum_le_tsum_norm hZ_sum
    _ ≤ 256 * Real.exp (-t₀ / 2) * ∑' ρ : ℂ,
          (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℝ) / (1 + (0 - ρ.im) ^ 2) :=
        (hZ_sum.tsum_le_tsum hZ_norm hdom).trans_eq tsum_mul_left
    _ ≤ 256 * Real.exp (-t₀ / 2) * (150 * L₀) := by
        gcongr; exact tsum_heckeZeroMult_div_one_add_sq_le _ 0
    _ = 38400 * L₀ * Real.exp (-t₀ / 2) := by ring

end Helpers

section AbelianGRH

open scoped IsMulCommutative in
private theorem exists_abelian_grh_least_prime (E L : Type)
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (hdeg : 1 < Module.finrank ℚ L) (hGRH : NumberField.RiemannHypothesis L) (σ : L ≃ₐ[E] L) :
    ∃ 𝔓 : HeightOneSpectrum (𝓞 E),
      𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet E L (ConjClasses.mk σ) ∧
      Nat.Prime (Ideal.absNorm 𝔓.asIdeal) ∧
      ¬ (Ideal.absNorm 𝔓.asIdeal ∣ (NumberField.discr L).natAbs) ∧
      (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤
        (49 * Real.exp 10 * (10 : ℝ) ^ 12) *
          (Real.log ((NumberField.discr L).natAbs : ℝ)) ^ 2 := by
  classical
  set L₀ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter L) 0
  have hL₀ : 1 < L₀ := one_lt_logConductorHeight _ 0
  set C₁ : ℝ := (10 : ℝ) ^ 6; set t₀ : ℝ := 2 * Real.log (C₁ * L₀)
  have ht₀_pos : 0 < t₀ := by
    dsimp only [t₀, C₁]; positivity [Real.log_pos (by nlinarith : 1 < (10 : ℝ) ^ 6 * L₀)]
  set M : ℕ := Nat.floor (Real.exp (t₀ + 10)); set D_L := (NumberField.discr L).natAbs
  have hlogD_gt1 := one_lt_log_natAbs_discr_of_one_lt_finrank hdeg
  have hL₀_le := logConductorHeight_one_zero_le_seven_mul_log_discr hdeg
  have ⟨hlogD_le_L₀, hfin_L_le⟩ : Real.log (D_L : ℝ) ≤ L₀ ∧ (Module.finrank ℚ L : ℝ) ≤ L₀ := by
    have := one_lt_log_four; have : (0 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
    dsimp only [L₀, D_L]; rw [logConductorHeight_def, abs_zero, zero_add, analyticConductor_one]
    exact ⟨by nlinarith, by nlinarith⟩
  have hcard_gal : (Nat.card (L ≃ₐ[E] L) : ℝ) = (Module.finrank E L : ℝ) := by
    exact_mod_cast IsGalois.card_aut_eq_finrank E L
  have htower : (Module.finrank ℚ E : ℝ) * (Module.finrank E L : ℝ) =
      (Module.finrank ℚ L : ℝ) := by exact_mod_cast Module.finrank_mul_finrank ℚ E L
  have hcard_le_L₀ : (Nat.card (L ≃ₐ[E] L) : ℝ) ≤ L₀ := by
    have : (1 : ℝ) ≤ (Module.finrank ℚ E : ℝ) :=
      Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := E))
    have : (0 : ℝ) ≤ (Module.finrank E L : ℝ) := Nat.cast_nonneg _; nlinarith
  have hexp_half : Real.exp (-t₀ / 2) = (C₁ * L₀)⁻¹ := by
    rw [show -t₀ / 2 = -Real.log (C₁ * L₀) by dsimp only [t₀]; ring,
      Real.exp_neg, Real.exp_log (by dsimp only [C₁]; nlinarith)]
  have hexp_full : Real.exp (-t₀) = (C₁ * L₀)⁻¹ ^ 2 := by
    rw [show -t₀ = ((2 : ℕ) : ℝ) * (-t₀ / 2) by push_cast; ring, Real.exp_nat_mul, hexp_half]
  have hL₀_ne : L₀ ≠ 0 := by linarith
  set ramBox := (degOneBox E M).filter fun A : (Ideal (𝓞 E))⁰ ↦ Ideal.absNorm A.1 ∣ D_L
  set unramBox := (degOneBox E M).filter fun A : (Ideal (𝓞 E))⁰ ↦ ¬ Ideal.absNorm A.1 ∣ D_L
  let c : ((L ≃ₐ[E] L) →* ℂˣ) → ℂ := fun χ ↦ (((χ σ)⁻¹ : ℂˣ) : ℂ)
  have hc_norm : ∀ χ, ‖c χ‖ = 1 := fun χ ↦ norm_inv_monoidHom_apply_eq_one χ σ
  let w : (Ideal (𝓞 E))⁰ → ℂ := fun A ↦
    (shiftedWeight t₀ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ)
  set S_unram : ℂ := ∑ A ∈ unramBox,
    (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, c χ * heckeVonMangoldt (primitiveArtinCharacter E L χ) A) * w A
  set S_ram : ℂ := ∑ A ∈ ramBox,
    (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, c χ * heckeVonMangoldt (primitiveArtinCharacter E L χ) A) * w A
  set S_rest : ℂ := ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, c χ *
    ∑ A ∈ nonDegOneBox E M, heckeVonMangoldt (primitiveArtinCharacter E L χ) A * w A
  set Z_sum : ℂ := ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, c χ *
    ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) * chebShiftedKernel t₀ ρ
  set S_main : ℂ := 1 - Z_sum
  have hmain_eq : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, c χ *
      ((@ite ℂ (primitiveArtinCharacter E L χ = 1) (Classical.propDecidable _) 1 0) -
        ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
          chebShiftedKernel t₀ ρ)) = S_main := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
    rw [show (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, c χ *
          @ite ℂ (primitiveArtinCharacter E L χ = 1) (Classical.propDecidable _) 1 0) =
        ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, if χ = 1 then (1 : ℂ) else 0 from
      Finset.sum_congr rfl fun χ _ ↦ by
        by_cases hχ : χ = 1
        · subst hχ; simp [c, primitiveArtinCharacter_one]
        · simp [hχ, mt (primitiveArtinCharacter_eq_one_iff (K := E) (L := L)).mp hχ],
      Finset.sum_ite_eq' Finset.univ (1 : (L ≃ₐ[E] L) →* ℂˣ)]; simp
  have hprime_eq : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, c χ *
      ∑' A : (Ideal (𝓞 E))⁰, heckeVonMangoldt (primitiveArtinCharacter E L χ) A * w A) =
      (S_ram + S_unram) + S_rest := by
    dsimp only [w]
    simp_rw [fun χ ↦ (tsum_heckeVonMangoldt_mul_shiftedWeight_eq_sum_normBox
        (primitiveArtinCharacter E L χ) t₀).trans (sum_normBox_eq_degOne_add_nonDegOne _),
      mul_add, Finset.sum_add_distrib]
    congr 1; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not (degOneBox E M)
      (fun A : (Ideal (𝓞 E))⁰ ↦ Ideal.absNorm A.1 ∣ D_L)]
    congr 1 <;> refine Finset.sum_congr rfl fun A _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_const : ∀ r : ℝ,
      (∑ _ : (L ≃ₐ[E] L) →* ℂˣ, r) = (Nat.card (L ≃ₐ[E] L) : ℝ) * r := fun r ↦ by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      card_monoidHom_eq_card]
  have herr_exp : ‖(S_ram + S_unram + S_rest) - S_main‖ ≤ 1 / 10 := by
    rw [← hprime_eq, ← hmain_eq, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
            ‖(∑' A : (Ideal (𝓞 E))⁰,
                heckeVonMangoldt (primitiveArtinCharacter E L χ) A * w A) -
              ((@ite ℂ (primitiveArtinCharacter E L χ = 1) (Classical.propDecidable _) 1 0) -
                ∑' ρ : ℂ, (heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℂ) *
                  chebShiftedKernel t₀ ρ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ by
            rw [← mul_sub, norm_mul, hc_norm, one_mul])
      _ ≤ ∑ _ : (L ≃ₐ[E] L) →* ℂˣ, (74802 * L₀ * Real.exp (-(t₀ + 5))) :=
          Finset.sum_le_sum fun χ _ ↦ (smoothedShiftedExplicitFormula _ ht₀_pos.le).trans
            (by have := logConductorHeight_primitiveArtinCharacter_le χ 0; gcongr)
      _ ≤ L₀ * (74802 * L₀ * Real.exp (-t₀)) := by
          rw [hsum_const]
          exact mul_le_mul hcard_le_L₀ (by gcongr; linarith) (by positivity) (by linarith)
      _ ≤ 1 / 10 := by rw [hexp_full]; dsimp only [C₁]; field_simp [hL₀_ne]; norm_num
  have herr_rest : ‖S_rest‖ ≤ 1 / 10 := by
    calc ‖S_rest‖ ≤ ∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
            ‖∑ A ∈ nonDegOneBox E M, heckeVonMangoldt (primitiveArtinCharacter E L χ) A * w A‖ :=
          (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun χ _ ↦ by rw [norm_mul, hc_norm, one_mul])
      _ ≤ ∑ _ : (L ≃ₐ[E] L) →* ℂˣ, (691 * (Module.finrank ℚ E : ℝ) * Real.exp (-t₀ / 2)) :=
          Finset.sum_le_sum fun χ _ ↦ (norm_sum_le _ _).trans <| by
            dsimp only [M, w]; simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (shiftedWeight_nonneg t₀ _)]
            exact sum_nonDegOne_norm_heckeVonMangoldt_mul_shiftedWeight_le _ ht₀_pos.le
      _ = 691 * (Module.finrank ℚ L : ℝ) * Real.exp (-t₀ / 2) := by
          rw [hsum_const, hcard_gal]; linear_combination 691 * Real.exp (-t₀ / 2) * htower
      _ ≤ 691 * L₀ * Real.exp (-t₀ / 2) := by gcongr
      _ ≤ 1 / 10 := by rw [hexp_half]; dsimp only [C₁]; field_simp [hL₀_ne]; norm_num
  have herr_ram : ‖S_ram‖ ≤ 1 / 10 := by
    have hpt : ∀ A ∈ ramBox, ‖(∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
          c χ * heckeVonMangoldt (primitiveArtinCharacter E L χ) A) * w A‖ ≤
        (Nat.card (L ≃ₐ[E] L) : ℝ) * Real.exp (-(t₀ + 5)) *
          Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) := fun A _ ↦ by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (shiftedWeight_nonneg t₀ _)]
      have h1 : ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
            c χ * heckeVonMangoldt (primitiveArtinCharacter E L χ) A‖ ≤
          (Nat.card (L ≃ₐ[E] L) : ℝ) * Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) :=
        calc ‖∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
                c χ * heckeVonMangoldt (primitiveArtinCharacter E L χ) A‖
            ≤ ∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
                ‖c χ * heckeVonMangoldt (primitiveArtinCharacter E L χ) A‖ := norm_sum_le _ _
          _ ≤ ∑ _ : (L ≃ₐ[E] L) →* ℂˣ, Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) :=
              Finset.sum_le_sum fun χ _ ↦ by
                rw [norm_mul, hc_norm, one_mul]
                exact norm_heckeVonMangoldt_le (primitiveArtinCharacter E L χ) A
          _ = (Nat.card (L ≃ₐ[E] L) : ℝ) * Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) :=
              hsum_const _
      have := Real.log_nonneg (Nat.one_le_cast.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A))
      exact (mul_le_mul h1 (shiftedWeight_le_exp_shift t₀ _) (shiftedWeight_nonneg t₀ _)
        (by positivity)).trans_eq (by ring)
    calc ‖S_ram‖ ≤ (Nat.card (L ≃ₐ[E] L) : ℝ) * Real.exp (-(t₀ + 5)) *
            ∑ A ∈ ramBox, Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm)
      _ ≤ (Module.finrank ℚ L : ℝ) * Real.log (D_L : ℝ) * Real.exp (-(t₀ + 5)) := by
          refine (mul_le_mul_of_nonneg_left (sum_ramDegOneBox_le (E := E) (L := L) M)
            (by positivity)).trans_eq ?_
          rw [hcard_gal]; linear_combination Real.log (D_L : ℝ) * Real.exp (-(t₀ + 5)) * htower
      _ ≤ L₀ * L₀ * Real.exp (-t₀) :=
          mul_le_mul (mul_le_mul hfin_L_le hlogD_le_L₀ (by linarith) (by linarith))
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      _ ≤ 1 / 10 := by rw [hexp_full]; dsimp only [C₁]; field_simp [hL₀_ne]; norm_num
  have herr_Z : ‖Z_sum‖ ≤ 1 / 10 := (zero_sum_grh_norm_le hGRH σ ht₀_pos.le).trans (by
    rw [hexp_half]; dsimp only [L₀, C₁]
    have hL₀_pos' : 0 < logConductorHeight (1 : PrimitiveRayClassCharacter L) 0 := by linarith
    field_simp [hL₀_pos'.ne']; norm_num)
  have hS_unram_ne : S_unram ≠ 0 := fun h0 ↦ by
    have hre_1 : (1 : ℝ) = S_ram.re + S_rest.re + Z_sum.re +
        (-(S_ram + S_unram + S_rest - S_main)).re := by
      simpa [sub_eq_add_neg] using congrArg Complex.re (show (1 : ℂ) =
        S_ram + S_rest + Z_sum - (S_ram + S_unram + S_rest - S_main) by
          rw [h0]; dsimp only [S_main]; ring)
    have hneg : (-(S_ram + S_unram + S_rest - S_main)).re ≤
        ‖S_ram + S_unram + S_rest - S_main‖ :=
      (norm_neg (S_ram + S_unram + S_rest - S_main)) ▸ Complex.re_le_norm _
    linarith [Complex.re_le_norm S_ram, Complex.re_le_norm S_rest, Complex.re_le_norm Z_sum]
  obtain ⟨A, hA_mem, hA_nz⟩ : ∃ A ∈ unramBox,
      (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, c χ *
        heckeVonMangoldt (primitiveArtinCharacter E L χ) A) * w A ≠ 0 := by
    by_contra hall; push Not at hall; exact hS_unram_ne (Finset.sum_eq_zero hall)
  have hf := Finset.mem_filter.mp hA_mem
  obtain ⟨hA_M, hA_isPrime, hA_prime⟩ := mem_degOneBox.mp hf.1
  have hle_bound : (Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ≤
      (49 * Real.exp 10 * (10 : ℝ) ^ 12) * (Real.log (D_L : ℝ)) ^ 2 := by
    have hexp_t0 : Real.exp (t₀ + 10) = Real.exp 10 * C₁ ^ 2 * L₀ ^ 2 := by
      rw [Real.exp_add, show t₀ = ((2 : ℕ) : ℝ) * Real.log (C₁ * L₀) by dsimp only [t₀]; norm_num,
        Real.exp_nat_mul, Real.exp_log (by dsimp only [C₁]; nlinarith)]
      ring
    have := mul_le_mul_of_nonneg_left (show L₀ ^ 2 ≤ 49 * (Real.log (D_L : ℝ)) ^ 2 by nlinarith)
      (by positivity : 0 ≤ Real.exp 10 * C₁ ^ 2)
    have hAM := (Nat.cast_le.mpr hA_M).trans (Nat.floor_le (Real.exp_pos _).le)
    dsimp only [M, C₁] at hAM this ⊢; linarith
  let 𝔓 : HeightOneSpectrum (𝓞 E) := ⟨A.1, hA_isPrime, nonZeroDivisors.coe_ne_zero A⟩
  have : 𝔓.asIdeal.IsMaximal := 𝔓.isMaximal
  have hP_eq : (⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩ : (Ideal (𝓞 E))⁰) = A :=
    Subtype.ext rfl
  have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 E) Q :=
    fun Q _ _ ↦ isUnramifiedAt_of_prime_absNorm_not_dvd_discr (𝔓 := 𝔓) hA_prime hf.2 Q
  have hsum_eval : (∑ χ : (L ≃ₐ[E] L) →* ℂˣ, c χ *
        heckeVonMangoldt (primitiveArtinCharacter E L χ) A) =
      (if (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out = σ then
        (Nat.card (L ≃ₐ[E] L) : ℂ) else 0) * (Real.log (Ideal.absNorm 𝔓.asIdeal) : ℂ) := by
    have : NeZero ((Monoid.exponent (L ≃ₐ[E] L) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    rw [← CommGroup.sum_inv_mul_monoidHom_apply_eq_ite, Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    dsimp only [c]; rw [← hP_eq, heckeVonMangoldt_primitiveArtinCharacter_of_unramified χ 𝔓 hur]
    ring
  have hout_eq : (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out = σ := by
    by_contra hne; have hnz := left_ne_zero_of_mul hA_nz
    rw [hsum_eval, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul] at hnz; exact hnz rfl
  refine ⟨𝔓, (mem_frobeniusPrimeSet_iff_artinSymbol_eq hur (ConjClasses.mk σ)).mpr ?_,
    hA_prime, hf.2, hle_bound⟩
  rw [← hout_eq]; exact (Quotient.out_eq _).symm

end AbelianGRH

section GeneralGaloisGRH

private def comapHeightOneSpectrum {K K₀ : Type*} [Field K] [Field K₀]
    (e : 𝓞 K ≃+* 𝓞 K₀) (v₀ : HeightOneSpectrum (𝓞 K₀)) :
    HeightOneSpectrum (𝓞 K) :=
  ⟨v₀.asIdeal.comap e, Ideal.comap_isPrime e v₀.asIdeal, fun hbot ↦ v₀.ne_bot (by
    have := congrArg (Ideal.map e) hbot
    rwa [Ideal.map_comap_eq_self_of_equiv e v₀.asIdeal, Ideal.map_bot] at this)⟩

private theorem comapHeightOneSpectrum_absNorm {K K₀ : Type*} [Field K] [NumberField K]
    [Field K₀] [NumberField K₀] (e : 𝓞 K ≃+* 𝓞 K₀) (v₀ : HeightOneSpectrum (𝓞 K₀)) :
    Ideal.absNorm (comapHeightOneSpectrum e v₀).asIdeal = Ideal.absNorm v₀.asIdeal :=
  Ideal.absNorm_comap_of_ringEquiv e v₀.asIdeal

private theorem exists_galois_grh_least_prime_zero (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (hdeg : 1 < Module.finrank ℚ L) (hGRH : NumberField.RiemannHypothesis L)
    (C : ConjClasses (L ≃ₐ[K] L)) :
    ∃ v : HeightOneSpectrum (𝓞 K),
      v ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C ∧
      Nat.Prime (Ideal.absNorm v.asIdeal) ∧
      ¬ (Ideal.absNorm v.asIdeal ∣ (NumberField.discr L).natAbs) ∧
      (Ideal.absNorm v.asIdeal : ℝ) ≤
        (49 * Real.exp 10 * (10 : ℝ) ^ 12) *
          (Real.log ((NumberField.discr L).natAbs : ℝ)) ^ 2 := by
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  let E := IntermediateField.fixedField (Subgroup.zpowers σ)
  have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  have : IsMulCommutative (L ≃ₐ[E] L) := ⟨⟨AlgEquiv.fixedField_zpowers_mul_comm σ⟩⟩
  have : IsAbelianGalois E L := {}
  obtain ⟨P, hP_mem, hP_prime, hP_ndvd, hP_le⟩ :=
    exists_abelian_grh_least_prime (↥E) L hdeg hGRH σ.toFixedFieldAlgEquiv
  let p : HeightOneSpectrum (𝓞 K) := P.under (𝓞 K)
  have hdeg1 : P.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    by_contra hne; have hpos := Ideal.inertiaDeg_pos (R := 𝓞 K) (q := P.asIdeal)
    exact (TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.mp
      (TauCeti.mem_higherDegreePrimes_of_one_lt_inertiaDeg (K := K) (by omega))) hP_prime
  have hnorm_eq := HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one hdeg1
  have hnot_ram : p ∉ NumberField.Chebotarev.ramifiedPrimes K L := by
    rw [mem_ramifiedPrimes_iff, not_not]
    exact fun Q _ _ ↦ isUnramifiedAt_of_prime_absNorm_not_dvd_discr
      (hnorm_eq ▸ hP_prime) (hnorm_eq ▸ hP_ndvd) Q
  exact ⟨p, (inertiaDeg_eq_one_iff_under_mem_frobeniusPrimeSet σ hP_mem hnot_ram).mp hdeg1,
    hnorm_eq ▸ hP_prime, hnorm_eq ▸ hP_ndvd, hnorm_eq ▸ hP_le⟩

private theorem riemannHypothesis_of_ringEquiv {K₁ K₂ : Type*}
    [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (e : K₁ ≃+* K₂)
    (h : NumberField.RiemannHypothesis K₁) : NumberField.RiemannHypothesis K₂ := by
  let eO := NumberField.RingOfIntegers.mapRingEquiv e
  let eNZ : (Ideal (𝓞 K₁))⁰ ≃ (Ideal (𝓞 K₂))⁰ :=
    { toFun := fun I ↦ ⟨I.1.comap eO.symm, by
        rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors, Ideal.absNorm_comap_of_ringEquiv,
          Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]; exact I.2⟩
      invFun := fun J ↦ ⟨J.1.comap eO, by
        rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors, Ideal.absNorm_comap_of_ringEquiv,
          Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]; exact J.2⟩
      left_inv := fun ⟨I, _⟩ ↦ Subtype.ext (Ideal.ext fun x ↦ by simp)
      right_inv := fun ⟨J, _⟩ ↦ Subtype.ext (by
        change (J.comap eO).comap eO.symm = J
        rw [Ideal.comap_symm, Ideal.map_comap_eq_self_of_equiv]) }
  have heq : dedekindZetaC K₁ = dedekindZetaC K₂ := by
    rw [dedekindZetaC_def, dedekindZetaC_def, show NumberField.dedekindZeta K₁ =
        NumberField.dedekindZeta K₂ from funext fun s ↦ by
      simp_rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
      refine LSeries_congr (fun {n} _ ↦ ?_) s
      rw [TauCeti.normCoeff_apply, TauCeti.normCoeff_apply]
      refine finsum_eq_of_bijective eNZ eNZ.bijective fun I ↦ ?_
      dsimp only [eNZ]; by_cases hI : Ideal.absNorm (I : Ideal (𝓞 K₁)) = n <;> simp [hI]]
  exact fun s hs0 hs1 hz ↦ h s hs0 hs1 (heq ▸ hz)

private theorem isArithFrobAt_comap_ringEquiv
    {K₀ L₀ K L : Type*} [Field K₀] [Field L₀] [Field K] [Field L] [Algebra K₀ L₀] [Algebra K L]
    (eK : K₀ ≃+* K) (eL : L₀ ≃+* L)
    (hcomp : ∀ x : K₀, eL (algebraMap K₀ L₀ x) = algebraMap K L (eK x))
    {σ : L ≃ₐ[K] L} {σ₀ : L₀ ≃ₐ[K₀] L₀} (hσ : ∀ y : L₀, σ (eL y) = eL (σ₀ y))
    {Q₀ : Ideal (𝓞 L₀)} (hFrob : IsArithFrobAt (𝓞 K₀) σ₀ Q₀) :
    IsArithFrobAt (𝓞 K) σ (Q₀.comap (RingOfIntegers.mapRingEquiv eL.symm)) := by
  set eOK := RingOfIntegers.mapRingEquiv eK; set eOL := RingOfIntegers.mapRingEquiv eL
  set Q := Q₀.comap (RingOfIntegers.mapRingEquiv eL.symm)
  have hunder : Q.under (𝓞 K) = (Q₀.under (𝓞 K₀)).comap eOK.symm := by
    ext x; simp only [Ideal.mem_comap, Q]
    rw [show (RingOfIntegers.mapRingEquiv eL.symm) (algebraMap (𝓞 K) (𝓞 L) x) =
        algebraMap (𝓞 K₀) (𝓞 L₀) (eOK.symm x) from eOL.injective (by
      rw [show eOL (algebraMap (𝓞 K₀) (𝓞 L₀) (eOK.symm x)) =
          algebraMap (𝓞 K) (𝓞 L) (eOK (eOK.symm x)) from Subtype.ext (hcomp _),
        eOK.apply_symm_apply, ← RingOfIntegers.mapRingEquiv_symm, eOL.apply_symm_apply])]
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Nat.card (𝓞 K₀ ⧸ Q₀.under (𝓞 K₀)) :=
    hunder ▸ Nat.card_congr ((Ideal.quotientEquiv _ _ eOK.symm
      (Ideal.map_comap_eq_self_of_equiv eOK.symm (Q₀.under (𝓞 K₀))).symm).toEquiv)
  have hact : ∀ y : 𝓞 L, RingOfIntegers.mapRingEquiv eL.symm (σ • y) =
      σ₀ • RingOfIntegers.mapRingEquiv eL.symm y := fun y ↦ Subtype.ext (eL.injective (by
    change eL (eL.symm (σ y.1)) = eL (σ₀ (eL.symm y.1))
    rw [eL.apply_symm_apply, ← hσ, eL.apply_symm_apply]))
  intro y
  change (RingOfIntegers.mapRingEquiv eL.symm) (σ • y - y ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) ∈ Q₀
  rw [map_sub, map_pow, hact, hcard]; exact hFrob _

/-- **Conditional Lagarias–Odlyzko GRH Chebotarev least-prime theorem** in full universe
generality `{u, v}` for `1 < [L : ℚ]`. -/
theorem lagariasOdlyzko_grh_least_prime_of_one_lt_finrank.{u, v} :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L]
        [Algebra K L] [IsGalois K L],
        1 < Module.finrank ℚ L → NumberField.RiemannHypothesis L →
        ∀ C : ConjClasses (L ≃ₐ[K] L),
          ∃ v ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C,
            Nat.Prime (Ideal.absNorm v.asIdeal) ∧
            (Ideal.absNorm v.asIdeal : ℝ) ≤
              C₀ * (Real.log ((NumberField.discr L).natAbs : ℝ)) ^ 2 := by
  refine ⟨49 * Real.exp 10 * (10 : ℝ) ^ 12, by positivity, fun K L _ _ _ _ _ _ hdeg hGRH C ↦ ?_⟩
  let _ : Small.{0} K := small_of_injective (Module.finBasis ℚ K).equivFun.injective
  let _ : Small.{0} L := small_of_injective (Module.finBasis ℚ L).equivFun.injective
  let eK := Shrink.ringEquiv.{0} K; let eL := Shrink.ringEquiv.{0} L
  let eL_alg : Shrink.{0} L ≃ₐ[ℚ] L := AlgEquiv.ofRingEquiv (f := eL) fun _ ↦ by simp
  have _ : CharZero (Shrink.{0} K) := eK.toRingHom.charZero
  have _ : CharZero (Shrink.{0} L) := eL.toRingHom.charZero
  have _ : FiniteDimensional ℚ (Shrink.{0} K) :=
    Module.Finite.equiv (AlgEquiv.ofRingEquiv (f := eK) fun _ ↦ by simp).toLinearEquiv.symm
  have _ : FiniteDimensional ℚ (Shrink.{0} L) := Module.Finite.equiv eL_alg.toLinearEquiv.symm
  have _ : NumberField (Shrink.{0} K) := {}; have _ : NumberField (Shrink.{0} L) := {}
  let _ : Algebra (Shrink.{0} K) (Shrink.{0} L) :=
    ((eL.symm.toRingHom.comp (algebraMap K L)).comp eK.toRingHom).toAlgebra
  have hcomp_hom :
      (algebraMap (Shrink.{0} K) (Shrink.{0} L)).comp (eK.symm : K →+* Shrink.{0} K) =
        (eL.symm : L →+* Shrink.{0} L).comp (algebraMap K L) := RingHom.ext fun x ↦ by
    change eL.symm (algebraMap K L (eK (eK.symm x))) = _; rw [eK.apply_symm_apply]; rfl
  have _ : IsGalois (Shrink.{0} K) (Shrink.{0} L) := IsGalois.of_equiv_equiv hcomp_hom
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  let σ₀ : Shrink.{0} L ≃ₐ[Shrink.{0} K] Shrink.{0} L :=
    AlgEquiv.ofRingEquiv (f := (eL.trans σ.toRingEquiv).trans eL.symm) fun x ↦ by
      change eL.symm (σ (eL (eL.symm (algebraMap K L (eK x))))) = _
      rw [eL.apply_symm_apply, σ.commutes]; rfl
  obtain ⟨v₀, hv₀_mem, hv₀_prime, hv₀_ndvd, hv₀_le⟩ := exists_galois_grh_least_prime_zero
    (Shrink.{0} K) (Shrink.{0} L) (by rwa [eL_alg.toLinearEquiv.finrank_eq])
    (riemannHypothesis_of_ringEquiv eL.symm hGRH) (ConjClasses.mk σ₀)
  obtain ⟨Q₀, hQ₀_frob⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv₀_mem
  set eOK_inv := RingOfIntegers.mapRingEquiv eK.symm
  set eOL_inv := RingOfIntegers.mapRingEquiv eL.symm
  let v := comapHeightOneSpectrum eOK_inv v₀
  have hv_norm := comapHeightOneSpectrum_absNorm eOK_inv v₀
  have hdiscr_eq := NumberField.discr_eq_discr_of_ringEquiv L eL.symm
  have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q := fun Q _ _ ↦
    isUnramifiedAt_of_prime_absNorm_not_dvd_discr
      (hv_norm ▸ hv₀_prime) (by rw [hdiscr_eq, hv_norm]; exact hv₀_ndvd) Q
  set Q := Q₀.1.comap eOL_inv
  have : Q.IsPrime := Ideal.comap_isPrime eOL_inv Q₀.1
  have : Q.LiesOver v.asIdeal := ⟨by
    ext x; simp only [Ideal.mem_comap, Q, v, comapHeightOneSpectrum]
    rw [show eOL_inv (algebraMap (𝓞 K) (𝓞 L) x) =
        algebraMap (𝓞 (Shrink.{0} K)) (𝓞 (Shrink.{0} L)) (eOK_inv x) from Subtype.ext (by
      change eL.symm (algebraMap K L x.1) =
        algebraMap (Shrink.{0} K) (Shrink.{0} L) (eK.symm x.1)
      exact (RingHom.congr_fun hcomp_hom x.1).symm),
      ← Ideal.mem_under (A := 𝓞 (Shrink.{0} K)), ← Q₀.2.2.over]⟩
  exact ⟨v, mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur Q (isArithFrobAt_comap_ringEquiv eK eL
      (fun x ↦ eL.apply_symm_apply _) (fun y ↦ (eL.apply_symm_apply _).symm) hQ₀_frob),
    hv_norm ▸ hv₀_prime, by rw [hdiscr_eq, hv_norm]; exact hv₀_le⟩

private def ratEquivOfFinrankOne (F : Type*) [Field F] [NumberField F]
    (hF : Module.finrank ℚ F = 1) : ℚ ≃+* F :=
  (AlgEquiv.ofBijective (Algebra.ofId ℚ F) ⟨(algebraMap ℚ F).injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (Algebra.ofId ℚ F).toLinearMap) (by rw [Module.finrank_self ℚ, hF])).mp
      (algebraMap ℚ F).injective⟩).toRingEquiv

private theorem exists_grh_least_prime_finrank_one.{u, v}
    (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hdeg1 : Module.finrank ℚ L = 1)
    (C : ConjClasses (L ≃ₐ[K] L)) :
    ∃ v ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C,
      Nat.Prime (Ideal.absNorm v.asIdeal) ∧
      (Ideal.absNorm v.asIdeal : ℝ) ≤
        (49 * Real.exp 10 * (10 : ℝ) ^ 12) *
          max 1 ((Real.log ((NumberField.discr L).natAbs : ℝ)) ^ 2) := by
  have hmul := Module.finrank_mul_finrank ℚ K L
  have := Module.finrank_pos (R := ℚ) (M := K); have := Module.finrank_pos (R := K) (M := L)
  have hK1 : Module.finrank ℚ K = 1 := by nlinarith
  have hKL1 : Module.finrank K L = 1 := by nlinarith
  let eK := ratEquivOfFinrankOne K hK1; let eL := ratEquivOfFinrankOne L hdeg1
  have hdiscrL : (NumberField.discr L).natAbs = 1 := by
    rw [NumberField.discr_eq_discr_of_ringEquiv L eL.symm, NumberField.discr_rat]; decide
  obtain ⟨v₀, hv₀⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  let v := comapHeightOneSpectrum (RingOfIntegers.mapRingEquiv eK.symm) v₀
  have hv_norm : Ideal.absNorm v.asIdeal = 2 := by rw [comapHeightOneSpectrum_absNorm, hv₀]
  have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q := fun Q _ _ ↦
    isUnramifiedAt_of_prime_absNorm_not_dvd_discr (hv_norm ▸ Nat.prime_two)
      (by rw [hv_norm, hdiscrL]; decide) Q
  have : Subsingleton (ConjClasses (L ≃ₐ[K] L)) := by
    have : Subsingleton (L ≃ₐ[K] L) :=
      Finite.card_le_one_iff_subsingleton.mp (by rw [IsGalois.card_aut_eq_finrank K L, hKL1])
    exact ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective a
      obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective b; rw [Subsingleton.elim x y]⟩
  refine ⟨v, (mem_frobeniusPrimeSet_iff_artinSymbol_eq hur C).mpr (Subsingleton.elim _ _),
    hv_norm ▸ Nat.prime_two, ?_⟩
  rw [hv_norm, hdiscrL]; norm_num
  have h1 : (1 : ℝ) ≤ Real.exp 10 := Real.one_le_exp (by norm_num); nlinarith

/-- **Conditional Lagarias–Odlyzko GRH Chebotarev least-prime theorem** in full universe
generality `{u, v}` for arbitrary finite Galois extensions `L / K` of number fields. -/
theorem lagariasOdlyzko_grh_least_prime.{u, v} :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L]
        [Algebra K L] [IsGalois K L],
        NumberField.RiemannHypothesis L →
        ∀ C : ConjClasses (L ≃ₐ[K] L),
          ∃ v ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C,
            Nat.Prime (Ideal.absNorm v.asIdeal) ∧
            (Ideal.absNorm v.asIdeal : ℝ) ≤
              C₀ * max 1 ((Real.log ((NumberField.discr L).natAbs : ℝ)) ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hgt1⟩ := lagariasOdlyzko_grh_least_prime_of_one_lt_finrank.{u, v}
  refine ⟨max C₀ (49 * Real.exp 10 * (10 : ℝ) ^ 12), by positivity,
    fun K L _ _ _ _ _ _ hGRH C ↦ ?_⟩
  have hLpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  by_cases hdeg1 : Module.finrank ℚ L = 1
  · obtain ⟨v, hv_mem, hv_prime, hv_le⟩ := exists_grh_least_prime_finrank_one K L hdeg1 C
    exact ⟨v, hv_mem, hv_prime, hv_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity))⟩
  · obtain ⟨v, hv_mem, hv_prime, hv_le⟩ := hgt1 K L (by omega) hGRH C
    exact ⟨v, hv_mem, hv_prime, hv_le.trans (mul_le_mul (le_max_left _ _) (le_max_right _ _)
      (by positivity) (by positivity))⟩

end GeneralGaloisGRH

end NumberField.Chebotarev

end
