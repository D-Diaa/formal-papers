/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.BhargavaFactorial.BandZeroBound
public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi

import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Unconditional Quantitative Error Term in the Prime Ideal Theorem

This module proves unconditionally (under standard Lean axioms only) the Prime Ideal Theorem
with quantitative error term `ψ_K(x) = x + O_K(x / (log x)^2)` for every number field `K`,
together with its concrete bound for `2 ≤ x` and rational specialization to `Chebyshev.psi`
over `ℚ`.

## Main declarations

- `NumberField.primePsi_eq_of_ringEquiv`: invariance of `TauCeti.primePsi K Set.univ` under a ring
  isomorphism `K₁ ≃+* K₂`.
- `Rat.primePsi_univ_eq_chebyshevPsi`: identification
  `TauCeti.primePsi ℚ Set.univ x = Chebyshev.psi x`.
- `NumberField.isBigO_primePsi_sub_id_div_log_sq`: unconditional asymptotic error term
  `(fun x : ℝ ↦ TauCeti.primePsi K Set.univ x - x) =O[Filter.atTop] fun x : ℝ ↦ x / Real.log x ^ 2`.
- `NumberField.exists_abs_primePsi_sub_le_div_log_sq`: concrete quantitative bound
  `∃ C > 0, ∀ x : ℝ, 2 ≤ x → |TauCeti.primePsi K Set.univ x - x| ≤ C * x / Real.log x ^ 2`.
- `Rat.isBigO_primePsi_sub_id_div_log_sq`, `Rat.isBigO_chebyshevPsi_sub_id_div_log_sq`,
  `Rat.exists_abs_chebyshevPsi_sub_le_div_log_sq`: rational specializations over `ℚ`.
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain MeasureTheory Set TauCeti TauCeti.LFunctions
open scoped BigOperators nonZeroDivisors NumberField Topology

namespace NumberField

section ExplicitFormulaError

private abbrev trivChar (K : Type) [Field K] [NumberField K] :
    GlobalNumberFields.RayClassCharacter (GlobalNumberFields.Modulus.one K) := 1

private def rTrap (K : Type) [Field K] [NumberField K] (a b c d L : ℝ) : ℝ :=
  ∑ᶠ n : ℕ, (rayClassLogDerivCoeff (trivChar K) n).re *
    Real.trapezoidalContourWeight a b c d (Real.log (n : ℝ) / L)

private lemma pow_div_factorial_le_exp {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    u ^ n / (Nat.factorial n : ℝ) ≤ Real.exp u :=
  (Finset.single_le_sum (fun k _ ↦ div_nonneg (pow_nonneg hu k) (Nat.cast_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (Real.sum_le_exp_of_nonneg hu (n + 1))

private lemma exp_neg_mul_pow_le {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (n : ℕ) :
    u ^ n * Real.exp (-c * u) ≤ (Nat.factorial n : ℝ) / c ^ n := by
  have h1 := pow_div_factorial_le_exp (mul_nonneg hc.le hu) n
  rw [mul_pow, div_le_iff₀ (by positivity)] at h1
  have h2 : u ^ n ≤ (Nat.factorial n : ℝ) / c ^ n * Real.exp (c * u) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  exact (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans_eq <| by
    rw [mul_assoc, ← Real.exp_add, show c * u + -c * u = 0 by ring, Real.exp_zero, mul_one]

private lemma exp_small_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hpos : 0 < 1 - t := by linarith
  have h2 : (1 - t)⁻¹ ≤ 1 + 2 * t := by rw [inv_le_iff_one_le_mul₀' hpos]; nlinarith
  exact (show Real.exp t = (Real.exp (-t))⁻¹ by rw [Real.exp_neg, inv_inv]).symm ▸
    (inv_anti₀ hpos h1).trans h2

private lemma rayClassLogDerivCoeff_one_eq_primeVonMangoldtCoeff
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    rayClassLogDerivCoeff (trivChar K) n =
      ((TauCeti.primeVonMangoldtCoeff K Set.univ n : ℝ) : ℂ) := by
  rw [rayClassLogDerivCoeff_def, PrimitiveRayClassCharacter.of_one,
    PrimitiveRayClassCharacter.character_one,
    GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
    TauCeti.IdealArithmeticFunction.vonMangoldtTransform_one, TauCeti.normCoeff_vonMangoldt]

private lemma mem_Icc_of_trapW_log_div_ne_zero {a b c d L : ℝ} (ha0 : 0 < a) (hab : a < b)
    (hcd : c < d) (hd1 : d ≤ 1) (hL : 0 < L) {n : ℕ}
    (hn : Real.trapezoidalContourWeight a b c d (Real.log (n : ℝ) / L) ≠ 0) :
    n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊ := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ hn
    (by subst h; simp [Real.trapezoidalContourWeight_eq_zero_of_notMem hab hcd
      fun h0 ↦ absurd h0.1 ha0.not_ge])
  have hmem : Real.log (n : ℝ) / L ∈ Set.Icc a d :=
    by_contra fun hnot ↦ hn (Real.trapezoidalContourWeight_eq_zero_of_notMem hab hcd hnot)
  exact Finset.mem_Icc.mpr ⟨hn_pos, Nat.le_floor <| (Real.exp_log (Nat.cast_pos.mpr hn_pos)) ▸
    Real.exp_le_exp.mpr (((div_le_iff₀ hL).mp hmem.2).trans (mul_le_of_le_one_left hL.le hd1))⟩

private lemma finsum_rayClassLogDerivCoeff_mul_trapW_eq {K : Type} [Field K] [NumberField K]
    {a b c d L : ℝ} (ha0 : 0 < a) (hab : a < b) (hcd : c < d) (hd1 : d ≤ 1) (hL : 0 < L) :
    (∑ᶠ n : ℕ, rayClassLogDerivCoeff (trivChar K) n *
        (Real.trapezoidalContourWeight a b c d (Real.log (n : ℝ) / L) : ℂ)) =
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊, rayClassLogDerivCoeff (trivChar K) n *
        (Real.trapezoidalContourWeight a b c d (Real.log (n : ℝ) / L) : ℂ) :=
  finsum_eq_sum_of_support_subset _ fun _ hn ↦ Finset.mem_coe.mpr <|
    mem_Icc_of_trapW_log_div_ne_zero ha0 hab hcd hd1 hL fun h ↦
      Function.mem_support.mp hn (by simp [h])

private lemma rTrap_eq_sum_primeVonMangoldtCoeff {K : Type} [Field K] [NumberField K]
    {a b c d L : ℝ} (ha0 : 0 < a) (hab : a < b) (hcd : c < d) (hd1 : d ≤ 1) (hL : 0 < L) :
    rTrap K a b c d L = ∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊,
      TauCeti.primeVonMangoldtCoeff K Set.univ n *
        Real.trapezoidalContourWeight a b c d (Real.log (n : ℝ) / L) := by
  rw [rTrap, finsum_eq_sum_of_support_subset _ fun _ hn ↦ Finset.mem_coe.mpr <|
    mem_Icc_of_trapW_log_div_ne_zero ha0 hab hcd hd1 hL fun h ↦
      Function.mem_support.mp hn (by simp [h])]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [rayClassLogDerivCoeff_one_eq_primeVonMangoldtCoeff, Complex.ofReal_re]

private lemma rTrap_error_le_uncond (K : Type) [Field K] [NumberField K] :
    ∃ C_err > (0 : ℝ), ∃ L₀ ≥ (10 : ℝ),
      ∀ {a b c L L' : ℝ}, L₀ ≤ L → 0 < a → a < b → b < c → c < 1 →
        2 / (b - a) + 2 / (1 - c) ≤ 9 * L ^ 3 → L ≤ L' → L' ≤ L + 1 →
        |rTrap K a b c 1 L' -
          L' * (bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-(L' : ℂ))).re| ≤
          C_err * (Real.exp L / L ^ 2) := by
  obtain ⟨c_ZFR, hc_ZFR, C_LO, hC_LO, hLO⟩ :=
    heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}.2.2.1
  obtain ⟨hband, hneg_orig_left, exc, hexc_spec, hzfr⟩ := hLO K (GlobalNumberFields.Modulus.one K)
  obtain ⟨horigin, hleft⟩ := (hneg_orig_left 1).2
  have hexc_lt : ∀ χ₁ β₁, exc = some (χ₁, β₁) → β₁ < 1 := fun χ₁ β₁ h ↦ (hexc_spec χ₁ β₁ h).2.2.1
  have hzfr' : ∀ ρ : ℂ, ρ ∈ criticalStrip → dedekindZetaC K ρ = 0 →
      exc ≠ some (trivChar K, ρ.re) ∨ ρ.im ≠ 0 →
      c_ZFR / Real.log ((modulusAnalyticConductor K (GlobalNumberFields.Modulus.one K) : ℝ) *
        (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re := fun ρ hcs hz hne ↦
    hzfr 1 ρ hcs (by simpa [rayClassHeckeL_one] using hz) hne
  obtain ⟨C_zero, hC_zero, hzero_all⟩ := tsum_criticalStrip_zero_trapezoidal_le hc_ZFR hC_LO
    (fun t ↦ hband 1 t) exc hexc_lt hzfr'
  set L₀ : ℝ := max 10
    ((Real.log (modulusAnalyticConductor K (GlobalNumberFields.Modulus.one K) : ℝ)) ^ 2)
  set C_orig : ℝ := 12 * (Module.finrank ℚ K : ℝ)
  set C_vert : ℝ := 27648 * C_LO * (∫ t : ℝ, (1 + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) *
    max (Real.log |(NumberField.discr K : ℝ)|) 1
  have hvTail_nn : 0 ≤ ∫ t : ℝ, (1 + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) :=
    MeasureTheory.integral_nonneg fun _ ↦ by positivity
  have hdLog_nn : 0 ≤ max (Real.log |(NumberField.discr K : ℝ)|) 1 :=
    zero_le_one.trans (le_max_right _ _)
  have hC_orig_nn : 0 ≤ C_orig := by positivity
  have hC_vert_nn : 0 ≤ C_vert :=
    mul_nonneg (mul_nonneg (by positivity) hvTail_nn) hdLog_nn
  refine ⟨C_zero + C_orig + C_vert, by linarith, L₀, le_max_left _ _,
    fun {a b c L L'} hL0 ha0 hab hbc hc1 hramp hLL' hL'1 ↦ ?_⟩
  have hL10 : 10 ≤ L := (le_max_left _ _).trans hL0
  have hLQ : (Real.log (modulusAnalyticConductor K (GlobalNumberFields.Modulus.one K) : ℝ)) ^ 2 ≤
      L := (le_max_right _ _).trans hL0
  have hL_pos : 0 < L := by linarith
  have hL'_pos : 0 < L' := by linarith
  have hL'_le2L : L' ≤ 2 * L := by linarith
  obtain ⟨hsum, _, heq⟩ := heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}.2.2.2.2.1
    K (GlobalNumberFields.Modulus.one K) 1
    (Real.isAdmissibleContourWeight_trapezoidalContourWeight ha0.le hab hbc hc1 le_rfl)
    (Real.one_lt_exp_iff.mpr hL'_pos)
  simp only [Real.log_exp L'] at hsum heq
  set z_zero : ℂ := ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
    (analyticOrderNatAt (rayClassHeckeL (trivChar K)) ρ : ℂ) *
      bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-ρ * (L' : ℂ))) ρ
  set z_orig : ℂ := (analyticOrderNatAt (rayClassHeckeL (trivChar K)) 0 : ℂ) *
    bilatLaplace (Real.trapezoidalContourWeight a b c 1) 0
  set z_vert : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
    (-(deriv (rayClassHeckeL (trivChar K)) (-1 / 2 + (t : ℂ) * Complex.I) /
        rayClassHeckeL (trivChar K) (-1 / 2 + (t : ℂ) * Complex.I))) *
      bilatLaplace (Real.trapezoidalContourWeight a b c 1)
        (-(-1 / 2 + (t : ℂ) * Complex.I) * (L' : ℂ))
  have hre_diff :
      rTrap K a b c 1 L' -
        L' * (bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-(L' : ℂ))).re =
      (-(L' : ℂ) * z_zero - (L' : ℂ) * z_orig + (L' : ℂ) * z_vert).re := by
    have h1 := congrArg (fun z : ℂ ↦ (L' : ℂ) * z) heq
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL'_pos.ne'), one_mul,
      Set.indicator_of_mem (Set.mem_singleton (1 : GlobalNumberFields.RayClassCharacter _))] at h1
    have hfin_re : (∑ᶠ n : ℕ, rayClassLogDerivCoeff (trivChar K) n *
          (Real.trapezoidalContourWeight a b c 1 (Real.log (n : ℝ) / L') : ℂ)).re =
        rTrap K a b c 1 L' := by
      rw [finsum_rayClassLogDerivCoeff_mul_trapW_eq (K := K) ha0 hab hc1 le_rfl hL'_pos,
        rTrap, finsum_eq_sum_of_support_subset _ fun _ hn ↦ Finset.mem_coe.mpr <|
          mem_Icc_of_trapW_log_div_ne_zero ha0 hab hc1 le_rfl hL'_pos fun h ↦
            Function.mem_support.mp hn (by simp [h]), Complex.re_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by simp
    have h1' : (∑ᶠ n : ℕ, rayClassLogDerivCoeff (trivChar K) n *
        (Real.trapezoidalContourWeight a b c 1 (Real.log (n : ℝ) / L') : ℂ)) =
        (L' : ℂ) * (bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-(L' : ℂ)) -
          z_zero - z_orig + z_vert) := by
      simpa only [trivChar, z_zero, z_orig, z_vert] using h1
    simpa [hfin_re] using congrArg Complex.re (by rw [h1']; ring :
      (∑ᶠ n : ℕ, rayClassLogDerivCoeff (trivChar K) n *
          (Real.trapezoidalContourWeight a b c 1 (Real.log (n : ℝ) / L') : ℂ)) -
        (L' : ℂ) * bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-(L' : ℂ)) =
        -(L' : ℂ) * z_zero - (L' : ℂ) * z_orig + (L' : ℂ) * z_vert)
  have hzero_bd := hzero_all ha0 hab hbc hc1 hramp hL10 hLQ hLL' hL'1 hsum
  have hvert_bd : L' * ‖z_vert‖ ≤ C_vert * (Real.exp L / L ^ 2) :=
    trapezoidalVertLineBound hC_LO hleft ha0 hab hbc hc1 hramp hL10 hLL'
  have horigin_bd : L' * ‖z_orig‖ ≤ C_orig * (Real.exp L / L ^ 2) := by
    have hz_norm : ‖z_orig‖ ≤ (Module.finrank ℚ K : ℝ) := by
      rw [norm_mul, Complex.norm_natCast]
      exact (mul_le_mul (Nat.cast_le.mpr horigin)
        (by simpa using Real.norm_bilatLaplace_trapezoidalContourWeight_le ha0.le hab hc1 le_rfl 0)
        (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (mul_one _)
    have hL3 : L ≤ 6 * (Real.exp L / L ^ 2) := by
      have h3 := pow_div_factorial_le_exp hL_pos.le 3
      rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num, div_le_iff₀ (by norm_num)] at h3
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith [show L * L ^ 2 = L ^ 3 by ring]
    calc L' * ‖z_orig‖ ≤ (2 * L) * (Module.finrank ℚ K : ℝ) :=
          mul_le_mul hL'_le2L hz_norm (norm_nonneg _) (by positivity)
      _ ≤ 2 * (Module.finrank ℚ K : ℝ) * (6 * (Real.exp L / L ^ 2)) := by
          rw [mul_assoc, mul_comm L, ← mul_assoc]; gcongr
      _ = C_orig * (Real.exp L / L ^ 2) := by dsimp only [C_orig]; ring
  have hnorm_re (z : ℂ) : |((L' : ℂ) * z).re| ≤ L' * ‖z‖ := (Complex.abs_re_le_norm _).trans_eq
    (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL'_pos.le])
  have hsum_tri :
      |rTrap K a b c 1 L' -
        L' * (bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-(L' : ℂ))).re| ≤
      L' * ‖z_zero‖ + L' * ‖z_orig‖ + L' * ‖z_vert‖ := by
    rw [hre_diff]; simp only [Complex.sub_re, Complex.add_re]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      (by simpa [neg_mul] using hnorm_re z_zero) (by simpa [neg_mul] using hnorm_re z_orig)))
      (hnorm_re z_vert))
  linarith [hsum_tri, hzero_bd, horigin_bd, hvert_bd]

private lemma primePsi_eq_sum_Icc_primeVonMangoldtCoeff (K : Type*) [Field K] [NumberField K]
    (x : ℝ) :
    TauCeti.primePsi K Set.univ x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, TauCeti.primeVonMangoldtCoeff K Set.univ n := by
  rw [TauCeti.primePsi_eq_sum_range, Nat.range_succ_eq_Icc_zero,
    ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), Finset.sum_insert (by simp),
    ArithmeticFunction.map_zero, zero_add, zero_add]

private lemma exists_primePsi_le_const_mul (K : Type*) [Field K] [NumberField K] :
    ∃ C_ψ > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → TauCeti.primePsi K Set.univ x ≤ C_ψ * x := by
  obtain ⟨C₀, hC₀⟩ := (TauCeti.primeIdealTheorem K).1.isBigO.bound
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hC₀
  set X : ℝ := max X₀ 1
  set C_ψ : ℝ := max (max C₀ 1) (TauCeti.primePsi K Set.univ X)
  refine ⟨C_ψ, lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _)),
    fun x hx1 ↦ ?_⟩
  rcases le_total X x with hle | hlt
  · have hb := hX₀ x ((le_max_left _ _).trans hle)
    rw [Real.norm_of_nonneg (TauCeti.primePsi_nonneg _ _),
      Real.norm_of_nonneg (zero_le_one.trans hx1)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (zero_le_one.trans hx1))
  · exact (TauCeti.primePsi_mono Set.univ hlt).trans <| (le_max_right (max C₀ 1) _).trans
      (le_mul_of_one_le_right (by positivity) hx1)

private lemma primePsi_upper_of_large {K : Type} [Field K] [NumberField K]
    {C_err C_ψ L₀ L : ℝ} (hC_ψ : 0 ≤ C_ψ) (hL₀ : 10 ≤ L₀) (hL_ge : L₀ ≤ L)
    (hpsi_ub : ∀ y : ℝ, 1 ≤ y → TauCeti.primePsi K Set.univ y ≤ C_ψ * y)
    (herr : ∀ {a b c L L' : ℝ}, L₀ ≤ L → 0 < a → a < b → b < c → c < 1 →
      2 / (b - a) + 2 / (1 - c) ≤ 9 * L ^ 3 → L ≤ L' → L' ≤ L + 1 →
      |rTrap K a b c 1 L' -
        L' * (bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-(L' : ℂ))).re| ≤
        C_err * (Real.exp L / L ^ 2)) :
    TauCeti.primePsi K Set.univ (Real.exp L) ≤
      Real.exp L + (C_err + 9 / 2 * C_ψ + 9) * (Real.exp L / L ^ 2) := by
  have hL10 : 10 ≤ L := hL₀.trans hL_ge; have hL_pos : 0 < L := by linarith
  set δ : ℝ := 1 / L ^ 2; have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 100 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set L_up : ℝ := L + δ; set a_up : ℝ := 1 / 6; set b_up : ℝ := L / (3 * L_up)
  set c_up : ℝ := L / L_up; have hLup_pos : 0 < L_up := by positivity
  have hab_up : a_up < b_up := by
    dsimp only [a_up, b_up, L_up]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hbc_up : b_up < c_up := div_lt_div_of_pos_left hL_pos (by positivity) (by linarith)
  have hc1_up : c_up < 1 := by dsimp only [c_up, L_up]; rw [div_lt_one hLup_pos]; linarith
  have hramp_up : 2 / (b_up - a_up) + 2 / (1 - c_up) ≤ 9 * L ^ 3 := by
    have hba : 1 / 12 ≤ b_up - a_up := by
      dsimp only [a_up, b_up, L_up]
      rw [div_sub_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]; nlinarith
    have hdc : 1 / (4 * L ^ 3) ≤ 1 - c_up := by
      dsimp only [c_up, L_up]; rw [show 1 - L / (L + δ) = δ / (L + δ) by field_simp; ring,
        div_le_div_iff₀ (by positivity) hLup_pos]
      dsimp only [δ]; field_simp [hL_pos.ne']; nlinarith
    have h1 : 2 / (b_up - a_up) ≤ 24 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hba).trans_eq (by norm_num)
    have h2 : 2 / (1 - c_up) ≤ 8 * L ^ 3 :=
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hdc).trans_eq
        (by field_simp [hL_pos.ne']; ring)
    have h24 : 24 ≤ L ^ 3 := by nlinarith [pow_pos hL_pos 2]
    linarith
  have herr_up := herr (L' := L_up) hL_ge (by norm_num : (0 : ℝ) < a_up) hab_up hbc_up hc1_up
    hramp_up (by dsimp only [L_up]; linarith) (by dsimp only [L_up]; linarith)
  have hsplit_psi : TauCeti.primePsi K Set.univ (Real.exp L) ≤
      TauCeti.primePsi K Set.univ (Real.exp (L / 3)) + rTrap K a_up b_up c_up 1 L_up := by
    rw [primePsi_eq_sum_Icc_primeVonMangoldtCoeff, primePsi_eq_sum_Icc_primeVonMangoldtCoeff,
      rTrap_eq_sum_primeVonMangoldtCoeff (by norm_num : (0 : ℝ) < a_up) hab_up hc1_up le_rfl
        hLup_pos]
    set N₀ : ℕ := ⌊Real.exp (L / 3)⌋₊; set N₁ : ℕ := ⌊Real.exp L⌋₊
    have hN₀₁ : N₀ ≤ N₁ := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
    have hN₁₂ : N₁ ≤ ⌊Real.exp L_up⌋₊ :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by dsimp only [L_up]; linarith))
    rw [show Finset.Icc 1 N₁ = Finset.Icc 1 N₀ ∪ Finset.Icc (N₀ + 1) N₁ from by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
    refine add_le_add le_rfl <| (Finset.sum_le_sum fun n hn ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
        fun n _ _ ↦ mul_nonneg (TauCeti.primeVonMangoldtCoeff_nonneg _ _)
          (Real.trapezoidalContourWeight_nonneg _ _ _ _ _))
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_lo : L / 3 < Real.log (n : ℝ) := (Real.log_exp (L / 3)) ▸
      Real.log_lt_log (Real.exp_pos _)
        ((Nat.lt_floor_add_one (Real.exp (L / 3))).trans_le (by exact_mod_cast hn_lo))
    have hlog_hi : Real.log (n : ℝ) ≤ L := (Real.log_exp L) ▸ Real.log_le_log hn_pos
      ((Nat.cast_le.mpr hn_hi).trans (Nat.floor_le (Real.exp_pos _).le))
    have hmem : Real.log (n : ℝ) / L_up ∈ Set.Icc b_up c_up :=
      ⟨(div_le_div_of_nonneg_right hlog_lo.le hLup_pos.le).trans_eq'
        (by dsimp only [b_up]; rw [div_div, mul_comm 3 L_up]),
        div_le_div_of_nonneg_right hlog_hi hLup_pos.le⟩
    rw [Real.trapezoidalContourWeight_eq_one_of_mem hab_up hc1_up hmem, mul_one]
  have hpsi_sm : TauCeti.primePsi K Set.univ (Real.exp (L / 3)) ≤
      (9 / 2 * C_ψ) * (Real.exp L / L ^ 2) := by
    have hexp2 : Real.exp (-(2 * L / 3)) ≤ (9 / 2) / L ^ 2 := by
      have h2 := exp_neg_mul_pow_le (show (0 : ℝ) < 2 / 3 by norm_num) hL_pos.le 2
      rwa [show (Nat.factorial 2 : ℝ) = 2 by norm_num, show -(2 / 3 : ℝ) * L = -(2 * L / 3) by ring,
        show (2 : ℝ) / (2 / 3) ^ 2 = 9 / 2 by norm_num, mul_comm,
        ← le_div_iff₀ (sq_pos_of_pos hL_pos)] at h2
    calc TauCeti.primePsi K Set.univ (Real.exp (L / 3)) ≤ C_ψ * Real.exp (L / 3) :=
          hpsi_ub (Real.exp (L / 3)) (Real.one_le_exp (by linarith))
      _ = C_ψ * Real.exp L * Real.exp (-(2 * L / 3)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ C_ψ * Real.exp L * ((9 / 2) / L ^ 2) :=
          mul_le_mul_of_nonneg_left hexp2 (mul_nonneg hC_ψ (Real.exp_pos _).le)
      _ = (9 / 2 * C_ψ) * (Real.exp L / L ^ 2) := by ring
  have hmain_up :
      L_up * (bilatLaplace (Real.trapezoidalContourWeight a_up b_up c_up 1) (-(L_up : ℂ))).re ≤
      Real.exp L + 2 * (Real.exp L / L ^ 2) := by
    have h1 :=
      Real.mul_re_bilatLaplace_trapezoidalContourWeight_neg_le hab_up hbc_up hc1_up hLup_pos
    have h2 : Real.exp (L_up * 1) ≤ Real.exp L * (1 + 2 * δ) := by
      rw [mul_one, show L_up = L + δ by rfl, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (exp_small_le_one_add_two_mul hδ_pos.le (by linarith))
        (Real.exp_pos _).le
    have h3 : Real.exp L * (1 + 2 * δ) = Real.exp L + 2 * (Real.exp L / L ^ 2) := by
      dsimp only [δ]; ring
    linarith [Real.exp_pos (L_up * a_up)]
  linarith [(abs_sub_le_iff.mp herr_up).1, Real.exp_pos L,
    show 0 ≤ Real.exp L / L ^ 2 by positivity]

private lemma primePsi_lower_of_large {K : Type} [Field K] [NumberField K]
    {C_err C_ψ L₀ L : ℝ} (hC_ψ : 0 ≤ C_ψ) (hL₀ : 10 ≤ L₀) (hL_ge : L₀ ≤ L)
    (herr : ∀ {a b c L L' : ℝ}, L₀ ≤ L → 0 < a → a < b → b < c → c < 1 →
      2 / (b - a) + 2 / (1 - c) ≤ 9 * L ^ 3 → L ≤ L' → L' ≤ L + 1 →
      |rTrap K a b c 1 L' -
        L' * (bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-(L' : ℂ))).re| ≤
        C_err * (Real.exp L / L ^ 2)) :
    Real.exp L - (C_err + 9 / 2 * C_ψ + 9) * (Real.exp L / L ^ 2) ≤
      TauCeti.primePsi K Set.univ (Real.exp L) := by
  have hL10 : 10 ≤ L := hL₀.trans hL_ge; have hL_pos : 0 < L := by linarith
  set δ : ℝ := 1 / L ^ 2; have hδ_pos : 0 < δ := by positivity
  set a_lo : ℝ := 1 / 3; set b_lo : ℝ := 1 / 2; set c_lo : ℝ := (L - δ) / L
  have hbc_lo : b_lo < c_lo := by
    dsimp only [b_lo, c_lo, δ]; rw [lt_div_iff₀ hL_pos]
    have : 1 / L ^ 2 ≤ 1 / 100 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hc1_lo : c_lo < 1 := by dsimp only [c_lo]; rw [div_lt_one hL_pos]; linarith
  have hramp_lo : 2 / (b_lo - a_lo) + 2 / (1 - c_lo) ≤ 9 * L ^ 3 := by
    have hba : b_lo - a_lo = 1 / 6 := by dsimp only [a_lo, b_lo]; norm_num
    have hdc : 1 - c_lo = 1 / L ^ 3 := by dsimp only [c_lo, δ]; field_simp [hL_pos.ne']; ring
    rw [hba, hdc, div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one]
    nlinarith [pow_pos hL_pos 2]
  have herr_lo := herr (L' := L) hL_ge (by norm_num : (0 : ℝ) < a_lo)
    (by norm_num : a_lo < b_lo) hbc_lo hc1_lo hramp_lo le_rfl (by linarith)
  have htrap_le : rTrap K a_lo b_lo c_lo 1 L ≤ TauCeti.primePsi K Set.univ (Real.exp L) := by
    rw [rTrap_eq_sum_primeVonMangoldtCoeff (by norm_num : (0 : ℝ) < a_lo)
      (by norm_num : a_lo < b_lo) hc1_lo le_rfl hL_pos, primePsi_eq_sum_Icc_primeVonMangoldtCoeff]
    exact Finset.sum_le_sum fun n _ ↦ mul_le_of_le_one_right
      (TauCeti.primeVonMangoldtCoeff_nonneg _ _) (Real.trapezoidalContourWeight_le_one _ _ _ _ _)
  have hmain_lo : Real.exp L - 9 * (Real.exp L / L ^ 2) ≤
      L * (bilatLaplace (Real.trapezoidalContourWeight a_lo b_lo c_lo 1) (-(L : ℂ))).re := by
    have h1 := Real.le_mul_re_bilatLaplace_trapezoidalContourWeight_neg
      (by norm_num : a_lo < b_lo) hbc_lo hc1_lo hL_pos
    have h_exp_c : Real.exp L - Real.exp L / L ^ 2 ≤ Real.exp (L * c_lo) := by
      rw [show L * c_lo = L - δ by dsimp only [c_lo]; field_simp [hL_pos.ne'], Real.exp_sub]
      calc Real.exp L - Real.exp L / L ^ 2 = Real.exp L * (1 - δ) := by dsimp only [δ]; ring
        _ ≤ Real.exp L * Real.exp (-δ) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-δ)]) (Real.exp_pos _).le
        _ = Real.exp L / Real.exp δ := by rw [Real.exp_neg, div_eq_mul_inv]
    have h_exp_b : Real.exp (L * b_lo) ≤ 8 * (Real.exp L / L ^ 2) := by
      rw [show L * b_lo = L / 2 by dsimp only [b_lo]; ring]
      have h2 := exp_neg_mul_pow_le (show (0 : ℝ) < 1 / 2 by norm_num) hL_pos.le 2
      rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num, show -(1 / 2 : ℝ) * L = -(L / 2) by ring,
        show (2 : ℝ) / (1 / 2) ^ 2 = 8 by norm_num, mul_comm,
        ← le_div_iff₀ (sq_pos_of_pos hL_pos)] at h2
      calc Real.exp (L / 2) = Real.exp L * Real.exp (-(L / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp L * (8 / L ^ 2) := by gcongr
        _ = 8 * (Real.exp L / L ^ 2) := by ring
    linarith
  linarith [(abs_sub_le_iff.mp herr_lo).2,
    show 0 ≤ 9 / 2 * C_ψ * (Real.exp L / L ^ 2) by positivity]

private lemma isBigO_primePsi_sub_id_div_log_sq_type (K : Type) [Field K] [NumberField K] :
    (fun x : ℝ ↦ TauCeti.primePsi K Set.univ x - x) =O[Filter.atTop]
      fun x : ℝ ↦ x / Real.log x ^ 2 := by
  obtain ⟨C_err, hC_err, L₀, hL₀, herr⟩ := rTrap_error_le_uncond K
  obtain ⟨C_ψ, hC_ψ, hpsi_ub⟩ := exists_primePsi_le_const_mul K
  refine Asymptotics.IsBigO.of_bound (C_err + 9 / 2 * C_ψ + 9)
    (Filter.eventually_atTop.mpr ⟨Real.exp L₀, fun x hx ↦ ?_⟩)
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos L₀) hx
  set L : ℝ := Real.log x
  have hL_ge : L₀ ≤ L := (Real.log_exp L₀).symm ▸ Real.log_le_log (Real.exp_pos L₀) hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg hx_pos.le (sq_nonneg _)),
    ← Real.exp_log hx_pos]
  exact abs_le.mpr
    ⟨by linarith [primePsi_lower_of_large hC_ψ.le hL₀ hL_ge herr],
      by linarith [primePsi_upper_of_large hC_ψ.le hL₀ hL_ge hpsi_ub herr]⟩

private lemma prime_map_ideal_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [IsDedekindDomain R₁] [IsDedekindDomain R₂] (e : R₁ ≃+* R₂) {P : Ideal R₁} (hP : Prime P) :
    Prime (Ideal.map (e : R₁ →+* R₂) P) := by
  have : P.IsPrime := Ideal.isPrime_of_prime hP
  exact Ideal.prime_of_isPrime (fun hbot ↦
    hP.ne_zero ((Ideal.map_eq_bot_iff_of_injective e.injective).mp hbot))
    (Ideal.map_isPrime_of_equiv e)

private lemma idealArithmeticFunction_map_vonMangoldt {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (e : K₁ ≃+* K₂) :
    IdealArithmeticFunction.map e
        (IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K₁) =
      (IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K₂) := by
  classical
  ext J; rw [IdealArithmeticFunction.map_apply]
  have hcomap_ne : Ideal.comap (NumberField.RingOfIntegers.mapRingEquiv e)
      (J : Ideal (𝓞 K₂)) ≠ ⊥ := fun h ↦
    nonZeroDivisors.coe_ne_zero J ((Ideal.comap_mapRingEquiv_eq_bot_iff _ e).mp h)
  rw [IdealArithmeticFunction.zeroExtend_of_ne (K := K₁) _ hcomap_ne]
  have hcomap_eq : Ideal.comap (NumberField.RingOfIntegers.mapRingEquiv e) (J : Ideal (𝓞 K₂)) =
      Ideal.map ((NumberField.RingOfIntegers.mapRingEquiv e).symm : 𝓞 K₂ →+* 𝓞 K₁)
        (J : Ideal (𝓞 K₂)) := (Ideal.map_symm (NumberField.RingOfIntegers.mapRingEquiv e)).symm
  by_cases hJ : IsPrimePow (J : Ideal (𝓞 K₂))
  · obtain ⟨P, n, hP, hn, hpow⟩ := hJ
    set P₁ := Ideal.map ((NumberField.RingOfIntegers.mapRingEquiv e).symm : 𝓞 K₂ →+* 𝓞 K₁) P
    have hpow₁ : P₁ ^ n =
        ((⟨Ideal.comap (NumberField.RingOfIntegers.mapRingEquiv e) (J : Ideal (𝓞 K₂)),
          mem_nonZeroDivisors_of_ne_zero hcomap_ne⟩ : (Ideal (𝓞 K₁))⁰) : Ideal (𝓞 K₁)) := by
      dsimp only [P₁]; rw [← Ideal.map_pow, hpow, ← hcomap_eq]
    rw [IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow
        (prime_map_ideal_of_ringEquiv _ hP) hn hpow₁,
      IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow hP hn hpow,
      show Ideal.absNorm P₁ = Ideal.absNorm P from
        Ideal.absNorm_map_of_ringEquiv (NumberField.RingOfIntegers.mapRingEquiv e).symm P]
  · have hnot : ¬ IsPrimePow
        ((⟨Ideal.comap (NumberField.RingOfIntegers.mapRingEquiv e) (J : Ideal (𝓞 K₂)),
          mem_nonZeroDivisors_of_ne_zero hcomap_ne⟩ : (Ideal (𝓞 K₁))⁰) : Ideal (𝓞 K₁)) := by
      rintro ⟨P₁, n, hP₁, hn, hpow₁⟩; apply hJ
      refine ⟨Ideal.map (NumberField.RingOfIntegers.mapRingEquiv e : 𝓞 K₁ →+* 𝓞 K₂) P₁, n,
        prime_map_ideal_of_ringEquiv _ hP₁, hn, ?_⟩
      dsimp only at hpow₁; rw [← Ideal.map_pow, hpow₁]
      exact Ideal.map_comap_of_surjective
        (NumberField.RingOfIntegers.mapRingEquiv e : 𝓞 K₁ →+* 𝓞 K₂)
        (NumberField.RingOfIntegers.mapRingEquiv e).surjective (J : Ideal (𝓞 K₂))
    rw [IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hnot,
      IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hJ]

/-- **Ring-isomorphism invariance of Chebyshev's `ψ` for number fields**: for any ring
isomorphism `e : K₁ ≃+* K₂`, `TauCeti.primePsi K₁ Set.univ x = TauCeti.primePsi K₂ Set.univ x` for
all `x : ℝ`. -/
theorem primePsi_eq_of_ringEquiv {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (e : K₁ ≃+* K₂) (x : ℝ) :
    TauCeti.primePsi K₁ Set.univ x = TauCeti.primePsi K₂ Set.univ x := by
  rw [primePsi_eq_sum_range, primePsi_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact Complex.ofReal_inj.mp (by rw [← normCoeff_vonMangoldt, ← normCoeff_vonMangoldt,
    ← idealArithmeticFunction_map_vonMangoldt e, normCoeff_map])

/-- **Unconditional Prime Ideal Theorem with quantitative error term**: for every number field
`K : Type*`,
`TauCeti.primePsi K Set.univ x - x = O(x / (Real.log x) ^ 2)` as `x → ∞`. -/
theorem isBigO_primePsi_sub_id_div_log_sq (K : Type*) [Field K] [NumberField K] :
    (fun x : ℝ ↦ TauCeti.primePsi K Set.univ x - x) =O[Filter.atTop]
      fun x : ℝ ↦ x / Real.log x ^ 2 := by
  let _ : Small.{0} K := small_of_injective (Module.finBasis ℚ K).repr.injective
  let K₀ : Type := Shrink.{0} K
  let eK : K₀ ≃ₐ[ℚ] K := Shrink.algEquiv.{0} ℚ K
  let _ : NumberField K₀ :=
    { to_charZero := RingHom.charZero eK.toRingHom
      to_finiteDimensional := Module.Finite.equiv eK.symm.toLinearEquiv }
  have heq : (fun x : ℝ ↦ TauCeti.primePsi K Set.univ x - x) =
      fun x : ℝ ↦ TauCeti.primePsi K₀ Set.univ x - x :=
    funext fun x ↦ by rw [primePsi_eq_of_ringEquiv eK.toRingEquiv x]
  rw [heq]; exact isBigO_primePsi_sub_id_div_log_sq_type K₀

/-- **Concrete quantitative Prime Ideal Theorem bound**: for every number field `K`, there exists
`C > 0` such that `|TauCeti.primePsi K Set.univ x - x| ≤ C * x / Real.log x ^ 2` for all
`2 ≤ x`. -/
theorem exists_abs_primePsi_sub_le_div_log_sq (K : Type*) [Field K] [NumberField K] :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      |TauCeti.primePsi K Set.univ x - x| ≤ C * x / Real.log x ^ 2 := by
  obtain ⟨C₁, hC₁⟩ := (isBigO_primePsi_sub_id_div_log_sq K).bound
  rw [Filter.eventually_atTop] at hC₁; obtain ⟨X₀, hX₀⟩ := hC₁
  set X : ℝ := max X₀ 2; have hX2 : 2 ≤ X := le_max_right _ _
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  set C_sm : ℝ := (TauCeti.primePsi K Set.univ X + X) * Real.log X ^ 2 / 2
  set C : ℝ := max (max C₁ 1) C_sm
  refine ⟨C, lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _)),
    fun x hx2 ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith); rw [mul_div_assoc]
  rcases le_total X x with hle | hlt
  · have hb := hX₀ x ((le_max_left _ _).trans hle)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg (by linarith) (sq_nonneg _))] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (div_nonneg (by linarith) (sq_nonneg _)))
  · have hdiv_ge : 2 / Real.log X ^ 2 ≤ x / Real.log x ^ 2 := div_le_div₀ (by positivity) hx2
      (sq_pos_of_pos hlogx_pos)
      (pow_le_pow_left₀ hlogx_pos.le (Real.log_le_log (by linarith) hlt) 2)
    have hpsi_le : |TauCeti.primePsi K Set.univ x - x| ≤ TauCeti.primePsi K Set.univ X + X :=
      abs_le.mpr ⟨by linarith [TauCeti.primePsi_nonneg (K := K) Set.univ x,
          TauCeti.primePsi_nonneg (K := K) Set.univ X, hlt],
        by linarith [TauCeti.primePsi_mono (K := K) Set.univ hlt, hx2, hX2]⟩
    have hCsm : TauCeti.primePsi K Set.univ X + X ≤ C * (2 / Real.log X ^ 2) :=
      (by dsimp only [C_sm]; field_simp [hlogX_pos.ne'] :
        TauCeti.primePsi K Set.univ X + X = C_sm * (2 / Real.log X ^ 2)).trans_le <|
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact hpsi_le.trans (hCsm.trans (mul_le_mul_of_nonneg_left hdiv_ge
      (by linarith [le_max_right C₁ 1, le_max_left (max C₁ 1) C_sm])))

end ExplicitFormulaError

end NumberField

namespace Rat

/-- Over `ℚ`, `TauCeti.primePsi ℚ Set.univ x` agrees with Mathlib's `Chebyshev.psi x`. -/
@[simp]
theorem primePsi_univ_eq_chebyshevPsi (x : ℝ) :
    TauCeti.primePsi ℚ Set.univ x = Chebyshev.psi x := by
  rw [primePsi_eq_sum_range, Chebyshev.psi_eq_sum_Icc, Nat.range_succ_eq_Icc_zero]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    obtain ⟨v, hv⟩ := _root_.Rat.HeightOneSpectrum.exists_absNorm_eq hp
    rw [_root_.Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    rw [← hv, primeVonMangoldtCoeff_rat_natGenerator_pow Set.univ v hk,
      ite_eq_left (Set.mem_univ v), hv, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · rw [primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hn,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]

/-- **Unconditional rational Prime Number Theorem with quantitative error term** for
`TauCeti.primePsi ℚ Set.univ`. -/
theorem isBigO_primePsi_sub_id_div_log_sq :
    (fun x : ℝ ↦ TauCeti.primePsi ℚ Set.univ x - x) =O[Filter.atTop]
      fun x : ℝ ↦ x / Real.log x ^ 2 :=
  NumberField.isBigO_primePsi_sub_id_div_log_sq ℚ

/-- **Unconditional Chebyshev Prime Number Theorem with quantitative error term**:
`Chebyshev.psi x - x = O(x / (Real.log x) ^ 2)` as `x → ∞`. -/
theorem isBigO_chebyshevPsi_sub_id_div_log_sq :
    (fun x : ℝ ↦ Chebyshev.psi x - x) =O[Filter.atTop]
      fun x : ℝ ↦ x / Real.log x ^ 2 := by
  simpa only [primePsi_univ_eq_chebyshevPsi] using isBigO_primePsi_sub_id_div_log_sq

/-- **Concrete quantitative Chebyshev error bound**: there exists `C > 0` such that
`|Chebyshev.psi x - x| ≤ C * x / Real.log x ^ 2` for all `2 ≤ x`. -/
theorem exists_abs_chebyshevPsi_sub_le_div_log_sq :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * x / Real.log x ^ 2 := by
  simpa only [primePsi_univ_eq_chebyshevPsi] using
    NumberField.exists_abs_primePsi_sub_le_div_log_sq ℚ

end Rat
