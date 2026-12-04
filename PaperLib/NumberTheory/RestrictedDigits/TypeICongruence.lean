module

public import PaperLib.NumberTheory.RestrictedDigits.GallagherCongruence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maynard Proposition 4.1: Type I Congruence Equidistribution Beyond the Square-Root Barrier

This module formalizes Sub-Pillar 3 of J. Maynard (2019), §5, Proposition 4.1: Bombieri–Vinogradov
Type I equidistribution of base-`10` missing-digit integers across arithmetic progressions of
modulus `q` coprime to `10` strictly beyond `(10 ^ k) ^ (1 / 2)`, up to the explicit level
`Q = ⌊((10 ^ k : ℕ) : ℝ) ^ (502 / 1000 : ℝ)⌋₊` (`θ = 502 / 1000 > 1 / 2`) whenever the 1-step
missing-digit Markov transfer bound satisfies `M ≤ 28 < 9 * √10`.

## Main Definitions and Results

1. **Sub-Critical Transfer Predicate and Markov Deduction**:
   - `HasSubCriticalDecimalTransfer`, `hasSubCriticalDecimalTransfer_iff`,
     `decimalTypeICutoff`, `decimalTypeICutoff_zero`, `decimal_subcritical_power_bounds`.
   - `hasSubCriticalDecimalTransfer_of_markov`: derives `HasSubCriticalDecimalTransfer d 28` for
     every `d < 10` directly from the 1-step `10`-point average bound `≤ 28`.
2. **Full-Range Stretched-Exponential and Log-Power Bombieri–Vinogradov Equidistribution**:
   - `omitsDigitModError_bombieri_vinogradov`, `strictZeroFreeModError_bombieri_vinogradov`:
     full-range level-`0.502` equidistribution with saving `C * 9 ^ k * exp(-c * √k)`.
   - `omitsDigit_harman_typeI_equidistribution`, `strictZeroFree_harman_typeI_equidistribution`:
     uniform residue-map `a : ℕ → ℕ` Type I sieve input forms for `1 ≤ d < 10` and `d = 0`.
   - `omitsDigitModError_bombieri_vinogradov_log_pow`,
     `strictZeroFreeModError_bombieri_vinogradov_log_pow`: arbitrary `k ^ (-A)` saving.
3. **Large-Conductor Power-Saving Equidistribution**:
   - `omitsDigitModError_large_conductor_power_saving`,
     `strictZeroFreeModError_large_conductor_power_saving`: pure power saving `(10 ^ k) ^ (-1/1000)`
     over coprime moduli without nontrivial divisors `≤ 10 ^ (k / 4)`.
-/

@[expose] public section

namespace Nat.RestrictedDigits.TypeICongruence

open Nat.RestrictedDigits.GallagherCongruence

/-! ### 1. Sub-Critical Transfer Predicate, Power Certificates, and 1-Step Markov Deduction -/

/-- Explicit Type I level-of-distribution modulus cutoff `⌊((10 ^ k : ℕ) : ℝ) ^ (502 / 1000)⌋₊`
(`\label{def:rd-t1-typeI-cutoff}`). -/
noncomputable def decimalTypeICutoff (k : ℕ) : ℕ :=
  ⌊((10 ^ k : ℕ) : ℝ) ^ (502 / 1000 : ℝ)⌋₊

/-- Definitional equality for `decimalTypeICutoff` (`\label{lem:rd-t1-typeI-cutoff-def}`). -/
theorem decimalTypeICutoff_def (k : ℕ) :
    decimalTypeICutoff k = ⌊((10 ^ k : ℕ) : ℝ) ^ (502 / 1000 : ℝ)⌋₊ := rfl

/-- At `k = 0`, `decimalTypeICutoff 0 = 1` (`\label{lem:rd-t1-typeI-cutoff-zero}`). -/
@[scoped simp]
theorem decimalTypeICutoff_zero : decimalTypeICutoff 0 = 1 := by
  rw [decimalTypeICutoff_def]
  norm_num

/-- Sub-critical base-`10` missing-digit `L^1` and derivative transfer predicate
(`\label{def:rd-t1-subcritical-transfer}`): `M ≤ 28` and for all `r : ℕ`,
`∫_0^1 ‖F_r(t)‖ dt ≤ (M / 10) ^ r` and `∫_0^1 ‖F_r'(t)‖ dt ≤ 400 * π * M ^ r`. -/
def HasSubCriticalDecimalTransfer (d : ℕ) (M : ℝ) : Prop :=
  M ≤ 28 ∧ ∀ r : ℕ,
    (∫ t in (0 : ℝ)..1, ‖digitFourierProd 10 d r t‖ ≤ (M / 10) ^ r) ∧
      (∫ t in (0 : ℝ)..1, ‖deriv (digitFourierProd 10 d r) t‖ ≤ 400 * Real.pi * M ^ r)

/-- Unfolding equivalence for `HasSubCriticalDecimalTransfer`
(`\label{lem:rd-t1-subcritical-transfer-iff}`). -/
@[scoped simp]
theorem hasSubCriticalDecimalTransfer_iff {d : ℕ} {M : ℝ} :
    HasSubCriticalDecimalTransfer d M ↔
      M ≤ 28 ∧ ∀ r : ℕ,
        (∫ t in (0 : ℝ)..1, ‖digitFourierProd 10 d r t‖ ≤ (M / 10) ^ r) ∧
          (∫ t in (0 : ℝ)..1, ‖deriv (digitFourierProd 10 d r) t‖ ≤
            400 * Real.pi * M ^ r) := Iff.rfl

/-- Sub-critical integer power certificates (`45 ^ 142 > 14 ^ 142 * 10 ^ 72` and
`28 ^ 71 < 9 ^ 71 * 10 ^ 35`) and induced decimal power bounds `28 / 90 ≤ 10 ^ (-507 / 1000)` and
`28 / 9 ≤ 10 ^ (493 / 1000)` (`\label{lem:rd-t1-subcritical-power-certs}`). -/
theorem decimal_subcritical_power_bounds :
    (14 : ℝ) ^ 142 * (10 : ℝ) ^ 72 < (45 : ℝ) ^ 142 ∧
      (28 : ℝ) ^ 71 < (9 : ℝ) ^ 71 * (10 : ℝ) ^ 35 ∧
      (28 / 90 : ℝ) ≤ (10 : ℝ) ^ (-(507 / 1000 : ℝ)) ∧
      (28 / 9 : ℝ) ≤ (10 : ℝ) ^ (493 / 1000 : ℝ) := by
  have h1 : (14 : ℝ) ^ 142 * (10 : ℝ) ^ 72 < (45 : ℝ) ^ 142 := by norm_num
  have h2 : (28 : ℝ) ^ 71 < (9 : ℝ) ^ 71 * (10 : ℝ) ^ 35 := by norm_num
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  refine ⟨h1, h2, ?_, ?_⟩
  · have hl1 := Real.log_lt_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hl1
    norm_num at hl1
    have hdiv1 : Real.log (28 / 90 : ℝ) = Real.log 14 - Real.log 45 := by
      rw [show (28 / 90 : ℝ) = 14 / 45 by norm_num, Real.log_div (by positivity) (by positivity)]
    have hexp1 := Real.exp_le_exp.mpr
      (show Real.log (28 / 90 : ℝ) ≤ Real.log 10 * (-(507 / 1000 : ℝ)) by linarith)
    rwa [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 10)]
      at hexp1
  · have hl2 := Real.log_lt_log (by positivity) h2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hl2
    norm_num at hl2
    have hdiv2 : Real.log (28 / 9 : ℝ) = Real.log 28 - Real.log 9 :=
      Real.log_div (by positivity) (by positivity)
    have hexp2 := Real.exp_le_exp.mpr
      (show Real.log (28 / 9 : ℝ) ≤ Real.log 10 * (493 / 1000 : ℝ) by linarith)
    rwa [Real.exp_log (by positivity), ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 10)]
      at hexp2

private lemma singleDigitSum_eq_digitFourierProd_one (b d : ℕ) (t : ℝ) :
    singleDigitSum b d t = digitFourierProd b d 1 t := by
  rw [digitFourierProd_def, Finset.range_one, Finset.prod_singleton, pow_zero, one_mul]

private lemma sum_range_intervalIntegral_div {g : ℝ → ℝ} (hg : Continuous g) (m : ℕ) :
    ∑ a ∈ Finset.range m, ∫ t in ((a : ℝ) / 10)..(((a + 1 : ℕ) : ℝ) / 10), g t =
      ∫ t in (0 : ℝ)..((m : ℝ) / 10), g t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private lemma integral_periodic_comp_ten {W : ℝ → ℝ} (hW_c : Continuous W)
    (hW_per : Function.Periodic W 1) :
    ∫ t in (0 : ℝ)..1, W (10 * t) = ∫ u in (0 : ℝ)..1, W u := by
  let g : ℝ → ℝ := fun t ↦ W (10 * t)
  have hg_c : Continuous g := hW_c.comp (continuous_const.mul continuous_id')
  have hpart := (sum_range_intervalIntegral_div hg_c 10).symm
  rw [show ((10 : ℕ) : ℝ) / 10 = 1 by norm_num] at hpart
  have heach : ∀ a ∈ Finset.range 10,
      ∫ u in (0 : ℝ)..1, W u = 10 * ∫ t in ((a : ℝ) / 10)..(((a + 1 : ℕ) : ℝ) / 10), g t :=
    fun a _ ↦ by
      have hcomp := intervalIntegral.integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1)
        (c := (1 / 10 : ℝ)) (by norm_num) ((a : ℝ) / 10)
      have h0 : (1 / 10 : ℝ) * 0 + (a : ℝ) / 10 = (a : ℝ) / 10 := by ring
      have h1 : (1 / 10 : ℝ) * 1 + (a : ℝ) / 10 = ((a + 1 : ℕ) : ℝ) / 10 := by
        push_cast
        ring
      rw [h0, h1, smul_eq_mul, show (1 / 10 : ℝ)⁻¹ = 10 by norm_num] at hcomp
      have hfun : (fun u : ℝ ↦ g ((1 / 10 : ℝ) * u + (a : ℝ) / 10)) = W := by
        ext u
        dsimp only [g]
        rw [show (10 : ℝ) * ((1 / 10 : ℝ) * u + (a : ℝ) / 10) = u + (a : ℕ) • (1 : ℝ) by
          rw [nsmul_eq_mul]
          ring]
        exact hW_per.nsmul a u
      rwa [hfun] at hcomp
  have hsum := Finset.sum_congr rfl heach
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum,
    ← hpart] at hsum
  linarith

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun u ↦ ∑ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha, Pi.add_def] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∑ i ∈ s, ∫ u in (0 : ℝ)..1, f i u = ∫ u in (0 : ℝ)..1, ∑ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hhead : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have htail : Continuous fun u ↦ ∑ i ∈ s, f i u :=
      continuous_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← intervalIntegral.integral_add (hhead.intervalIntegrable 0 1) (htail.intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun u _ ↦
      (Finset.sum_insert (f := fun i ↦ f i u) ha).symm

private lemma integral_singleDigitSum_mul_comp_ten_le {d : ℕ}
    (hmarkov : ∀ t : ℝ, ∑ a ∈ Finset.range 10,
      ‖∑ r ∈ (Finset.range 10).erase d,
        CircleMethod.stdExp ((r : ℝ) * ((t + (a : ℝ)) / 10))‖ ≤ 28)
    {W : ℝ → ℝ} (hW_c : Continuous W) (hW_nn : ∀ u, 0 ≤ W u) (hW_per : Function.Periodic W 1) :
    ∫ t in (0 : ℝ)..1, ‖singleDigitSum 10 d t‖ * W (10 * t) ≤
      (28 / 10 : ℝ) * ∫ u in (0 : ℝ)..1, W u := by
  have hS_c : Continuous fun t : ℝ ↦ ‖singleDigitSum 10 d t‖ := by
    simp_rw [singleDigitSum_eq_digitFourierProd_one]
    exact continuous_norm.comp (contDiff_digitFourierProd 10 d 1).continuous
  let g : ℝ → ℝ := fun t ↦ ‖singleDigitSum 10 d t‖ * W (10 * t)
  have hg_c : Continuous g := hS_c.mul (hW_c.comp (continuous_const.mul continuous_id'))
  have hpart := (sum_range_intervalIntegral_div hg_c 10).symm
  rw [show ((10 : ℕ) : ℝ) / 10 = 1 by norm_num] at hpart
  have heach : ∀ a ∈ Finset.range 10,
      ∫ u in (0 : ℝ)..1, ‖singleDigitSum 10 d ((u + (a : ℝ)) / 10)‖ * W u =
        10 * ∫ t in ((a : ℝ) / 10)..(((a + 1 : ℕ) : ℝ) / 10), g t := fun a _ ↦ by
    have hcomp := intervalIntegral.integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1)
      (c := (1 / 10 : ℝ)) (by norm_num) ((a : ℝ) / 10)
    have h0 : (1 / 10 : ℝ) * 0 + (a : ℝ) / 10 = (a : ℝ) / 10 := by ring
    have h1 : (1 / 10 : ℝ) * 1 + (a : ℝ) / 10 = ((a + 1 : ℕ) : ℝ) / 10 := by
      push_cast
      ring
    rw [h0, h1, smul_eq_mul, show (1 / 10 : ℝ)⁻¹ = 10 by norm_num] at hcomp
    have hfun : (fun u : ℝ ↦ g ((1 / 10 : ℝ) * u + (a : ℝ) / 10)) =
        fun u ↦ ‖singleDigitSum 10 d ((u + (a : ℝ)) / 10)‖ * W u := by
      ext u
      dsimp only [g]
      have harg : (1 / 10 : ℝ) * u + (a : ℝ) / 10 = (u + (a : ℝ)) / 10 := by ring
      have hW_eq : W (10 * ((1 / 10 : ℝ) * u + (a : ℝ) / 10)) = W u := by
        rw [show (10 : ℝ) * ((1 / 10 : ℝ) * u + (a : ℝ) / 10) = u + (a : ℕ) • (1 : ℝ) by
          rw [nsmul_eq_mul]
          ring]
        exact hW_per.nsmul a u
      rw [hW_eq, harg]
    rwa [hfun] at hcomp
  have hsum := Finset.sum_congr rfl heach
  rw [← Finset.mul_sum, ← hpart] at hsum
  have hint_sum : ∑ a ∈ Finset.range 10,
      ∫ u in (0 : ℝ)..1, ‖singleDigitSum 10 d ((u + (a : ℝ)) / 10)‖ * W u =
      ∫ u in (0 : ℝ)..1,
        (∑ a ∈ Finset.range 10, ‖singleDigitSum 10 d ((u + (a : ℝ)) / 10)‖) * W u := by
    have hi : ∀ a ∈ Finset.range 10,
        Continuous fun u ↦ ‖singleDigitSum 10 d ((u + (a : ℝ)) / 10)‖ * W u :=
      fun a _ ↦ (hS_c.comp ((continuous_id'.add continuous_const).div_const 10)).mul hW_c
    rw [intervalIntegral_sum_finset (Finset.range 10) hi]
    exact intervalIntegral.integral_congr fun u _ ↦ (Finset.sum_mul _ _ _).symm
  have hmono : ∫ u in (0 : ℝ)..1,
      (∑ a ∈ Finset.range 10, ‖singleDigitSum 10 d ((u + (a : ℝ)) / 10)‖) * W u ≤
      ∫ u in (0 : ℝ)..1, 28 * W u := by
    have hsum_c : Continuous fun u : ℝ ↦
        (∑ a ∈ Finset.range 10, ‖singleDigitSum 10 d ((u + (a : ℝ)) / 10)‖) * W u :=
      (continuous_sum_finset (Finset.range 10) fun a _ ↦
        hS_c.comp ((continuous_id'.add continuous_const).div_const 10)).mul hW_c
    refine intervalIntegral.integral_mono_on zero_le_one (hsum_c.intervalIntegrable 0 1)
      ((continuous_const.mul hW_c).intervalIntegrable 0 1) fun u _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (hW_nn u)
    simpa only [singleDigitSum_def] using hmarkov u
  rw [intervalIntegral.integral_const_mul] at hmono
  linarith

private lemma norm_deriv_singleDigitSum_ten_le (d : ℕ) (t : ℝ) :
    ‖deriv (singleDigitSum 10 d) t‖ ≤ 180 * Real.pi := by
  let R := (Finset.range 10).erase d
  have hterm : ∀ r ∈ R, HasDerivAt (fun s : ℝ ↦ CircleMethod.stdExp ((r : ℝ) * s))
      (CircleMethod.stdExp ((r : ℝ) * t) * (2 * Real.pi * Complex.I * (r : ℝ))) t := fun r _ ↦ by
    let c : ℂ := 2 * Real.pi * Complex.I * (r : ℝ)
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have hexp : (fun s : ℝ ↦ CircleMethod.stdExp ((r : ℝ) * s)) =
        fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) := by
      ext s
      rw [CircleMethod.stdExp_def]
      dsimp only [c]
      push_cast
      ring_nf
    rw [hexp]
    simpa only [CircleMethod.stdExp_def, c, Complex.ofReal_mul, Complex.ofReal_natCast,
      mul_assoc] using hlin.cexp
  have hsum : HasDerivAt (singleDigitSum 10 d)
      (∑ r ∈ R, CircleMethod.stdExp ((r : ℝ) * t) * (2 * Real.pi * Complex.I * (r : ℝ))) t := by
    have heq : singleDigitSum 10 d = ∑ r ∈ R, fun s : ℝ ↦ CircleMethod.stdExp ((r : ℝ) * s) := by
      ext s
      rw [singleDigitSum_def, Finset.sum_apply]
    rw [heq]
    exact HasDerivAt.sum hterm
  rw [hsum.deriv]
  have heach : ∀ r ∈ R,
      ‖CircleMethod.stdExp ((r : ℝ) * t) * (2 * Real.pi * Complex.I * (r : ℝ))‖ ≤
        18 * Real.pi := fun r hr ↦ by
    have hr_lt : r < 10 := Finset.mem_range.mp (Finset.mem_of_mem_erase hr)
    have hr_le : (r : ℝ) ≤ 9 := by exact_mod_cast Nat.le_sub_one_of_lt hr_lt
    rw [norm_mul, CircleMethod.norm_stdExp, one_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg r)]
    nlinarith [Real.pi_pos]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum heach).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (R.card : ℝ) ≤ 10 := by
    exact_mod_cast (Finset.card_erase_le (s := Finset.range 10) (a := d)).trans
      (by simp : (Finset.range 10).card ≤ 10)
  nlinarith [Real.pi_pos]

private lemma digitFourierProd_succ_eq (d r : ℕ) (t : ℝ) :
    digitFourierProd 10 d (r + 1) t =
      singleDigitSum 10 d t * digitFourierProd 10 d r (10 * t) := by
  rw [digitFourierProd_def, digitFourierProd_def, Finset.prod_range_succ', mul_comm]
  simp only [pow_zero, one_mul, pow_succ, mul_assoc, Nat.cast_ofNat]

/-- **Deduction of `HasSubCriticalDecimalTransfer d 28` from the 1-Step Markov Inequality**:
whenever the `10`-point decimal shift sum of `singleDigitSum 10 d` is bounded by `28` (`d < 10`),
both `L^1` and derivative `L^1` bounds of `HasSubCriticalDecimalTransfer d 28` hold for all `r : ℕ`
(`\label{thm:rd-t1-subcritical-of-markov}`). -/
theorem hasSubCriticalDecimalTransfer_of_markov {d : ℕ}
    (hmarkov : ∀ t : ℝ, ∑ a ∈ Finset.range 10,
      ‖∑ r ∈ (Finset.range 10).erase d,
        CircleMethod.stdExp ((r : ℝ) * ((t + (a : ℝ)) / 10))‖ ≤ 28) :
    HasSubCriticalDecimalTransfer d 28 := by
  have hrec : ∀ r : ℕ,
      (∫ t in (0 : ℝ)..1, ‖digitFourierProd 10 d r t‖ ≤ (28 / 10 : ℝ) ^ r) ∧
        (∫ t in (0 : ℝ)..1, ‖deriv (digitFourierProd 10 d r) t‖ ≤
          400 * Real.pi * ((28 : ℝ) ^ r - (28 / 10 : ℝ) ^ r)) := by
    intro r
    induction r with
    | zero =>
      have h0 : digitFourierProd 10 d 0 = fun _ : ℝ ↦ (1 : ℂ) :=
        funext (digitFourierProd_zero 10 d)
      rw [h0]
      simp [deriv_const']
    | succ r ih =>
      obtain ⟨ihF, ihD⟩ := ih
      have hFr_c : Continuous fun u ↦ ‖digitFourierProd 10 d r u‖ :=
        continuous_norm.comp (contDiff_digitFourierProd 10 d r).continuous
      have hDr_c : Continuous fun u ↦ ‖deriv (digitFourierProd 10 d r) u‖ :=
        continuous_norm.comp ((contDiff_digitFourierProd 10 d r).continuous_deriv le_rfl)
      have hFr_per : Function.Periodic (fun u ↦ ‖digitFourierProd 10 d r u‖) 1 :=
        fun u ↦ congrArg (‖·‖) (digitFourierProd_periodic 10 d r u)
      have hDr_per : Function.Periodic (fun u ↦ ‖deriv (digitFourierProd 10 d r) u‖) 1 :=
        fun u ↦ congrArg (‖·‖) (deriv_digitFourierProd_periodic 10 d r u)
      refine ⟨?_, ?_⟩
      · have hsplit : ∀ t : ℝ, ‖digitFourierProd 10 d (r + 1) t‖ =
            ‖singleDigitSum 10 d t‖ * ‖digitFourierProd 10 d r (10 * t)‖ := fun t ↦ by
          rw [digitFourierProd_succ_eq, norm_mul]
        simp_rw [hsplit]
        have htr := integral_singleDigitSum_mul_comp_ten_le hmarkov hFr_c
          (fun _ ↦ norm_nonneg _) hFr_per
        calc
          ∫ t in (0 : ℝ)..1, ‖singleDigitSum 10 d t‖ * ‖digitFourierProd 10 d r (10 * t)‖
            ≤ (28 / 10 : ℝ) * ∫ u in (0 : ℝ)..1, ‖digitFourierProd 10 d r u‖ := htr
          _ ≤ (28 / 10 : ℝ) * (28 / 10 : ℝ) ^ r :=
              mul_le_mul_of_nonneg_left ihF (by positivity)
          _ = (28 / 10 : ℝ) ^ (r + 1) := (_root_.pow_succ' _ _).symm
      · have hS_diff : ContDiff ℝ 1 (singleDigitSum 10 d) := by
          rw [funext (singleDigitSum_eq_digitFourierProd_one 10 d)]
          exact contDiff_digitFourierProd 10 d 1
        have hF_diff : ContDiff ℝ 1 (digitFourierProd 10 d r) := contDiff_digitFourierProd 10 d r
        have hpt : ∀ t : ℝ, ‖deriv (digitFourierProd 10 d (r + 1)) t‖ ≤
            180 * Real.pi * ‖digitFourierProd 10 d r (10 * t)‖ +
              ‖singleDigitSum 10 d t‖ * (10 * ‖deriv (digitFourierProd 10 d r) (10 * t)‖) :=
          fun t ↦ by
            have hdS : HasDerivAt (singleDigitSum 10 d) (deriv (singleDigitSum 10 d) t) t :=
              (hS_diff.differentiable one_ne_zero t).hasDerivAt
            have hdF : HasDerivAt (digitFourierProd 10 d r)
                (deriv (digitFourierProd 10 d r) (10 * t)) (10 * t) :=
              (hF_diff.differentiable one_ne_zero (10 * t)).hasDerivAt
            have hlin : HasDerivAt (fun s : ℝ ↦ (10 : ℝ) * s) 10 t := by
              simpa only [mul_one] using (hasDerivAt_id' t).const_mul (10 : ℝ)
            have hdF_comp := HasDerivAt.scomp (h := fun s : ℝ ↦ (10 : ℝ) * s) t hdF hlin
            have hprod := hdS.mul hdF_comp
            have hfn_eq :
                (singleDigitSum 10 d * (digitFourierProd 10 d r ∘ fun s : ℝ ↦ (10 : ℝ) * s)) =
                  digitFourierProd 10 d (r + 1) := by
              ext s
              exact (digitFourierProd_succ_eq d r s).symm
            rw [hfn_eq] at hprod
            rw [hprod.deriv, Function.comp_apply]
            have htri := norm_add_le
              (deriv (singleDigitSum 10 d) t * digitFourierProd 10 d r (10 * t))
              (singleDigitSum 10 d t * ((10 : ℝ) • deriv (digitFourierProd 10 d r) (10 * t)))
            rw [norm_mul, norm_mul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 10)]
              at htri
            have hm1 := mul_le_mul_of_nonneg_right
              (norm_deriv_singleDigitSum_ten_le d t)
              (norm_nonneg (digitFourierProd 10 d r (10 * t)))
            linarith
        have hc_lhs : Continuous fun t ↦ ‖deriv (digitFourierProd 10 d (r + 1)) t‖ :=
          continuous_norm.comp ((contDiff_digitFourierProd 10 d (r + 1)).continuous_deriv le_rfl)
        have hc_t1 : Continuous fun t ↦ 180 * Real.pi * ‖digitFourierProd 10 d r (10 * t)‖ :=
          continuous_const.mul (hFr_c.comp (continuous_const.mul continuous_id'))
        have hc_t2 : Continuous fun t ↦
            ‖singleDigitSum 10 d t‖ * (10 * ‖deriv (digitFourierProd 10 d r) (10 * t)‖) :=
          (continuous_norm.comp hS_diff.continuous).mul
            (continuous_const.mul (hDr_c.comp (continuous_const.mul continuous_id')))
        have hmono : ∫ t in (0 : ℝ)..1, ‖deriv (digitFourierProd 10 d (r + 1)) t‖ ≤
            ∫ t in (0 : ℝ)..1,
              (180 * Real.pi * ‖digitFourierProd 10 d r (10 * t)‖ +
                ‖singleDigitSum 10 d t‖ * (10 * ‖deriv (digitFourierProd 10 d r) (10 * t)‖)) :=
          intervalIntegral.integral_mono_on zero_le_one (hc_lhs.intervalIntegrable 0 1)
            ((hc_t1.add hc_t2).intervalIntegrable 0 1) fun t _ ↦ hpt t
        rw [intervalIntegral.integral_add (hc_t1.intervalIntegrable (0 : ℝ) 1)
          (hc_t2.intervalIntegrable (0 : ℝ) 1), intervalIntegral.integral_const_mul,
          integral_periodic_comp_ten hFr_c hFr_per] at hmono
        have hW2_c : Continuous fun u ↦ (10 : ℝ) * ‖deriv (digitFourierProd 10 d r) u‖ :=
          continuous_const.mul hDr_c
        have htr2 := integral_singleDigitSum_mul_comp_ten_le hmarkov hW2_c
          (fun _ ↦ by positivity) (fun u ↦ congrArg ((10 : ℝ) * ·) (hDr_per u))
        rw [intervalIntegral.integral_const_mul] at htr2
        have hb1 := mul_le_mul_of_nonneg_left ihF (by positivity : (0 : ℝ) ≤ 180 * Real.pi)
        have hb2 := mul_le_mul_of_nonneg_left ihD (by positivity : (0 : ℝ) ≤ 28)
        have hpi_nn : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
        have hr_nn : (0 : ℝ) ≤ (28 / 10 : ℝ) ^ r := by positivity
        have hslack : 180 * Real.pi * (28 / 10 : ℝ) ^ r +
            28 * (400 * Real.pi * ((28 : ℝ) ^ r - (28 / 10 : ℝ) ^ r)) ≤
            400 * Real.pi * ((28 : ℝ) ^ (r + 1) - (28 / 10 : ℝ) ^ (r + 1)) := by
          rw [_root_.pow_succ, _root_.pow_succ]
          nlinarith
        linarith
  rw [hasSubCriticalDecimalTransfer_iff]
  refine ⟨le_rfl, fun r ↦ ⟨(hrec r).1, (hrec r).2.trans ?_⟩⟩
  have hr_nn : (0 : ℝ) ≤ (28 / 10 : ℝ) ^ r := by positivity
  nlinarith [Real.pi_pos]

/-! ### 2. Dyadic Farey Transfer, Lowest-Terms Reduction, and Maynard Proposition 4.1 -/

private lemma dyadic_reduced_fourier_le {d Q₁ k r : ℕ} (hd : d < 10)
    (htrans : HasSubCriticalDecimalTransfer d 28) (hQ₁ : 1 ≤ Q₁) (hrk : r ≤ k) :
    ∑ q₁ ∈ Finset.Ioc Q₁ (2 * Q₁),
      (1 / (q₁ : ℝ)) * ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
        ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖ ≤
      (9 : ℝ) ^ k * (4 * (Q₁ : ℝ) * (28 / 90 : ℝ) ^ r +
        (400 * Real.pi / (Q₁ : ℝ)) * (28 / 9 : ℝ) ^ r) := by
  have hQ₁_pos : (0 : ℝ) < Q₁ := Nat.cast_pos.mpr hQ₁
  have hstep1 : ∑ q₁ ∈ Finset.Ioc Q₁ (2 * Q₁),
        (1 / (q₁ : ℝ)) * ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
          ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖ ≤
      (1 / (Q₁ : ℝ)) * (9 : ℝ) ^ (k - r) * ∑ q₁ ∈ Finset.Ioc Q₁ (2 * Q₁),
        ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
          ‖digitFourierProd 10 d r ((u₁ : ℝ) / (q₁ : ℝ))‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q₁ hq₁ ↦ ?_
    have hinv : 1 / (q₁ : ℝ) ≤ 1 / (Q₁ : ℝ) :=
      one_div_le_one_div_of_le hQ₁_pos (by exact_mod_cast (Finset.mem_Ioc.mp hq₁).1.le)
    have hinner : ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
          ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖ ≤
        (9 : ℝ) ^ (k - r) * ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
          ‖digitFourierProd 10 d r ((u₁ : ℝ) / (q₁ : ℝ))‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u₁ _ ↦
        by simpa using norm_digitFourierProd_split_le hd hrk ((u₁ : ℝ) / (q₁ : ℝ))
    exact (mul_le_mul hinv hinner (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (by positivity)).trans_eq (mul_assoc _ _ _).symm
  have hgal := l1_gallagher_farey_dyadic hQ₁ (contDiff_digitFourierProd 10 d r)
    (digitFourierProd_periodic 10 d r)
  obtain ⟨hL1, hderivL1⟩ := (hasSubCriticalDecimalTransfer_iff.mp htrans).2 r
  have hgal_tr : ∑ q₁ ∈ Finset.Ioc Q₁ (2 * Q₁),
        ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
          ‖digitFourierProd 10 d r ((u₁ : ℝ) / (q₁ : ℝ))‖ ≤
      4 * ((Q₁ : ℝ) ^ 2) * (28 / 10 : ℝ) ^ r + 400 * Real.pi * (28 : ℝ) ^ r := by
    linarith [mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ 4 * ((Q₁ : ℝ) ^ 2))]
  have h9k : (9 : ℝ) ^ k = (9 : ℝ) ^ (k - r) * (9 : ℝ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hrk]
  have hp1 : (9 : ℝ) ^ r * (28 / 90 : ℝ) ^ r = (28 / 10 : ℝ) ^ r := by
    rw [← mul_pow]
    norm_num
  have hp2 : (9 : ℝ) ^ r * (28 / 9 : ℝ) ^ r = (28 : ℝ) ^ r := by
    rw [← mul_pow]
    norm_num
  refine hstep1.trans ((mul_le_mul_of_nonneg_left hgal_tr (by positivity)).trans_eq ?_)
  rw [h9k, ← hp1, ← hp2]
  have hQ₁_ne : (Q₁ : ℝ) ≠ 0 := hQ₁_pos.ne'
  field_simp [hQ₁_ne]

private lemma dyadic_reduced_fourier_unified {d Q₁ k t₀ : ℕ} (hd : d < 10)
    (htrans : HasSubCriticalDecimalTransfer d 28) (hQ₁_lo : 10 ^ t₀ ≤ Q₁)
    (hQ₁_hi : (Q₁ : ℝ) ≤ (10 : ℝ) ^ ((502 / 1000 : ℝ) * (k : ℝ))) :
    ∑ q₁ ∈ Finset.Ioc Q₁ (2 * Q₁),
      (1 / (q₁ : ℝ)) * ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
        ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖ ≤
      (40 + 400 * Real.pi) * (9 : ℝ) ^ k *
        ((392 / 405 : ℝ) ^ t₀ + (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ))) := by
  have hQ₁ : 1 ≤ Q₁ := le_trans (Nat.one_le_pow t₀ 10 (by decide)) hQ₁_lo
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rcases le_or_gt (2 * Nat.log 10 Q₁) k with hle | hgt
  · set t : ℕ := Nat.log 10 Q₁
    have ht₀ : t₀ ≤ t := Nat.le_log_of_pow_le (by decide : 1 < 10) hQ₁_lo
    have h10t_le : (10 : ℝ) ^ t ≤ (Q₁ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 10 (by omega)
    have hQ₁_lt : (Q₁ : ℝ) ≤ 10 * (10 : ℝ) ^ t := by
      have hlt_nat : Q₁ ≤ 10 * 10 ^ t := by
        simpa only [pow_succ'] using (Nat.lt_pow_succ_log_self (by decide : 1 < 10) Q₁).le
      exact_mod_cast hlt_nat
    have hterm1 : (Q₁ : ℝ) * (28 / 90 : ℝ) ^ (2 * t) ≤ 10 * (392 / 405 : ℝ) ^ t := by
      refine (mul_le_mul_of_nonneg_right hQ₁_lt (by positivity)).trans_eq ?_
      rw [pow_mul, mul_assoc, ← mul_pow]
      norm_num
    have hinv : 1 / (Q₁ : ℝ) ≤ (1 / 10 : ℝ) ^ t := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) h10t_le
    have hterm2 : (400 * Real.pi / (Q₁ : ℝ)) * (28 / 9 : ℝ) ^ (2 * t) ≤
        400 * Real.pi * (392 / 405 : ℝ) ^ t := by
      rw [show (400 * Real.pi / (Q₁ : ℝ)) * (28 / 9 : ℝ) ^ (2 * t) =
        400 * Real.pi * ((1 / (Q₁ : ℝ)) * (28 / 9 : ℝ) ^ (2 * t)) by ring]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hinv (by positivity)) (by positivity)).trans_eq ?_
      rw [pow_mul, ← mul_pow]
      norm_num
    have hpow_mono : (392 / 405 : ℝ) ^ t ≤ (392 / 405 : ℝ) ^ t₀ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) ht₀
    have hextra : (0 : ℝ) ≤ (40 + 400 * Real.pi) * (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)) := by
      positivity
    have hm_pi := mul_le_mul_of_nonneg_left hpow_mono (by positivity : (0 : ℝ) ≤ 400 * Real.pi)
    have hsum_in : 4 * (Q₁ : ℝ) * (28 / 90 : ℝ) ^ (2 * t) +
        (400 * Real.pi / (Q₁ : ℝ)) * (28 / 9 : ℝ) ^ (2 * t) ≤
        (40 + 400 * Real.pi) * ((392 / 405 : ℝ) ^ t₀ +
          (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ))) := by linarith
    refine (dyadic_reduced_fourier_le hd htrans hQ₁ hle).trans ?_
    refine (mul_le_mul_of_nonneg_left hsum_in (by positivity)).trans_eq ?_
    ring
  · obtain ⟨_, _, hb1, hb2⟩ := decimal_subcritical_power_bounds
    have hb1_k : (28 / 90 : ℝ) ^ k ≤ (10 : ℝ) ^ (-(507 / 1000 : ℝ) * (k : ℝ)) := by
      refine (pow_le_pow_left₀ (by positivity) hb1 k).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hb2_k : (28 / 9 : ℝ) ^ k ≤ (10 : ℝ) ^ ((493 / 1000 : ℝ) * (k : ℝ)) := by
      refine (pow_le_pow_left₀ (by positivity) hb2 k).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hk_le_2log : (k : ℝ) ≤ 2 * (Nat.log 10 Q₁ : ℝ) := by exact_mod_cast hgt.le
    have hQ₁_half : (10 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) ≤ (Q₁ : ℝ) := by
      calc
        (10 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ))
          ≤ (10 : ℝ) ^ (Nat.log 10 Q₁ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (10 : ℝ) ^ (Nat.log 10 Q₁) := Real.rpow_natCast 10 _
        _ ≤ (Q₁ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 10 (by omega)
    have hterm1 : 4 * (Q₁ : ℝ) * (28 / 90 : ℝ) ^ k ≤
        4 * (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)) := by
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul hQ₁_hi hb1_k (by positivity) (by positivity)) (by positivity)).trans_eq ?_
      rw [← Real.rpow_add (by positivity)]
      congr 2
      ring
    have hinv : 1 / (Q₁ : ℝ) ≤ (10 : ℝ) ^ (-((1 / 2 : ℝ) * (k : ℝ))) := by
      rw [Real.rpow_neg (by positivity), ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hQ₁_half
    have hterm2 : (400 * Real.pi / (Q₁ : ℝ)) * (28 / 9 : ℝ) ^ k ≤
        400 * Real.pi * (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)) := by
      rw [show (400 * Real.pi / (Q₁ : ℝ)) * (28 / 9 : ℝ) ^ k =
        400 * Real.pi * ((1 / (Q₁ : ℝ)) * (28 / 9 : ℝ) ^ k) by ring]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul hinv hb2_k (by positivity) (by positivity)) (by positivity)).trans ?_
      rw [← Real.rpow_add (by positivity),
        show -((1 / 2 : ℝ) * (k : ℝ)) + (493 / 1000 : ℝ) * (k : ℝ) =
          -(7 / 1000 : ℝ) * (k : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
    have hextra : (0 : ℝ) ≤ (40 + 400 * Real.pi) * (392 / 405 : ℝ) ^ t₀ := by positivity
    have hrp_nn : (0 : ℝ) ≤ (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)) := by positivity
    have hsum_in2 : 4 * (Q₁ : ℝ) * (28 / 90 : ℝ) ^ k +
        (400 * Real.pi / (Q₁ : ℝ)) * (28 / 9 : ℝ) ^ k ≤
        (40 + 400 * Real.pi) * ((392 / 405 : ℝ) ^ t₀ +
          (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ))) := by linarith
    refine (dyadic_reduced_fourier_le hd htrans hQ₁ le_rfl).trans ?_
    refine (mul_le_mul_of_nonneg_left hsum_in2 (by positivity)).trans_eq ?_
    ring

private lemma sum_union_le_add {α : Type*} [DecidableEq α] (t₁ t₂ : Finset α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ t₁ ∪ t₂, f x ≤ (∑ x ∈ t₁, f x) + ∑ x ∈ t₂, f x := by
  linarith [Finset.sum_union_inter (s₁ := t₁) (s₂ := t₂) (f := f),
    Finset.sum_nonneg (s := t₁ ∩ t₂) fun x _ ↦ hf x]

private lemma sum_Ioc_le_dyadic_cover {A Q S : ℕ} (hcov : Q ≤ 2 ^ S * A)
    {w : ℕ → ℝ} (hw : ∀ q, 0 ≤ w q) :
    ∑ q ∈ Finset.Ioc A Q, w q ≤
      ∑ s ∈ (Finset.range S).filter (fun s ↦ 2 ^ s * A ≤ Q),
        ∑ q ∈ Finset.Ioc (2 ^ s * A) (2 * (2 ^ s * A)), w q := by
  induction S generalizing Q with
  | zero =>
    rw [Finset.Ioc_eq_empty (by simpa using hcov), Finset.sum_empty, Finset.range_zero,
      Finset.filter_empty, Finset.sum_empty]
  | succ S ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hle
    · rw [Finset.sum_insert (by simp)]
      have hsub : Finset.Ioc A Q ⊆
          Finset.Ioc A (2 ^ S * A) ∪ Finset.Ioc (2 ^ S * A) (2 * (2 ^ S * A)) := fun q hq ↦ by
        rw [Finset.mem_Ioc] at hq
        rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioc]
        have htop : Q ≤ 2 * (2 ^ S * A) := by simpa only [pow_succ', mul_assoc] using hcov
        omega
      have hunion := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ ↦ hw q)).trans
        (sum_union_le_add _ _ hw)
      have hfilt_sub : (Finset.range S).filter (fun s ↦ 2 ^ s * A ≤ 2 ^ S * A) ⊆
          (Finset.range S).filter (fun s ↦ 2 ^ s * A ≤ Q) := fun s hs ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.trans hle⟩
      have hfilt_mono := Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub
        (f := fun s ↦ ∑ q ∈ Finset.Ioc (2 ^ s * A) (2 * (2 ^ s * A)), w q)
        (fun _ _ _ ↦ Finset.sum_nonneg fun q _ ↦ hw q)
      linarith [ih (le_rfl : 2 ^ S * A ≤ 2 ^ S * A)]
    · exact ih (by omega)

private lemma harmonic_sum_Icc_le {Q k : ℕ} (hQ : Q ≤ 10 ^ k) :
    ∑ g ∈ Finset.Icc 1 Q, (1 / (g : ℝ)) ≤ 4 * (k : ℝ) + 1 := by
  let invf : ℕ → ℝ := fun g ↦ 1 / (g : ℝ)
  have hinv_nn : ∀ g : ℕ, 0 ≤ invf g := fun g ↦ by
    dsimp only [invf]
    positivity
  have hpow2 : ∀ M : ℕ, ∑ g ∈ Finset.Icc (1 : ℕ) (2 ^ M), invf g ≤ (M : ℝ) + 1 := fun M ↦ by
    induction M with
    | zero => simp [invf]
    | succ M ih =>
      let I₁ : Finset ℕ := Finset.Icc 1 (2 ^ M)
      let I₂ : Finset ℕ := Finset.Ioc (2 ^ M) (2 * 2 ^ M)
      have hsub : Finset.Icc (1 : ℕ) (2 ^ (M + 1)) ⊆ I₁ ∪ I₂ := fun g hg ↦ by
        rw [Finset.mem_Icc] at hg
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        have h2M : 2 ^ (M + 1) = 2 * 2 ^ M := pow_succ'
        omega
      have hu := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ ↦ hinv_nn g)).trans
        (sum_union_le_add I₁ I₂ hinv_nn)
      have hIoc : ∑ g ∈ I₂, invf g ≤ 1 := by
        have hle_c : ∑ g ∈ I₂, invf g ≤ ∑ _g ∈ I₂, (1 / ((2 ^ M : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun g hg ↦ one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (Finset.mem_Ioc.mp hg).1.le)
        refine hle_c.trans_eq ?_
        have hcard : I₂.card = 2 ^ M := by
          dsimp only [I₂]
          rw [Nat.card_Ioc]
          omega
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        exact mul_one_div_cancel (by positivity)
      push_cast
      linarith
  have hQ_2 : Q ≤ 2 ^ (4 * k) :=
    hQ.trans ((Nat.pow_le_pow_left (by decide : 10 ≤ 16) k).trans_eq
      (by rw [show (16 : ℕ) = 2 ^ 4 by decide, pow_mul]))
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hQ_2)
    (fun g _ _ ↦ hinv_nn g)).trans ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hpow2 (4 * k)

private lemma lowest_terms_reduction {Q : ℕ} (P : ℕ → Prop) [DecidablePred P]
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ q ∈ (Finset.Icc 1 Q).filter
        (fun q ↦ q.Coprime 10 ∧ ∀ q₁ ∈ Finset.Icc (2 : ℕ) q, q₁ ∣ q → P q₁),
      (1 / (q : ℝ)) * ∑ u ∈ Finset.Ico 1 q, f ((u : ℝ) / (q : ℝ)) ≤
    (∑ g ∈ Finset.Icc 1 Q, (1 / (g : ℝ))) *
      ∑ q₁ ∈ (Finset.Icc 2 Q).filter (fun q₁ ↦ q₁.Coprime 10 ∧ P q₁),
        (1 / (q₁ : ℝ)) * ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
          f ((u₁ : ℝ) / (q₁ : ℝ)) := by
  let M_orig := (Finset.Icc 1 Q).filter
    fun q ↦ q.Coprime 10 ∧ ∀ q₁ ∈ Finset.Icc (2 : ℕ) q, q₁ ∣ q → P q₁
  let S_orig : Finset (ℕ × ℕ) := (M_orig ×ˢ Finset.Ico 1 Q).filter fun p ↦ p.2 < p.1
  let M_red := (Finset.Icc 2 Q).filter fun q₁ ↦ q₁.Coprime 10 ∧ P q₁
  let S_red : Finset (ℕ × ℕ) :=
    (M_red ×ˢ Finset.Ico 1 Q).filter fun p ↦ p.2 < p.1 ∧ p.2.Coprime p.1
  let g_map : ℕ × ℕ → (ℕ × ℕ) × ℕ :=
    fun p ↦ ((p.1 / p.2.gcd p.1, p.2 / p.2.gcd p.1), p.2.gcd p.1)
  have hmaps : ∀ p ∈ S_orig, g_map p ∈ S_red ×ˢ Finset.Icc 1 Q := fun p hp ↦ by
    obtain ⟨hp_prod, huq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq_filt, hu_Q⟩ := Finset.mem_product.mp hp_prod
    obtain ⟨hq_Icc, hcop10, hP_div⟩ := Finset.mem_filter.mp hq_filt
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq_Icc
    obtain ⟨hu1, _⟩ := Finset.mem_Ico.mp hu_Q
    set g := p.2.gcd p.1
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left p.1 (by omega)
    have hg_dvd_q : g ∣ p.1 := Nat.gcd_dvd_right p.2 p.1
    have hg_dvd_u : g ∣ p.2 := Nat.gcd_dvd_left p.2 p.1
    have hu₁_lo : 1 ≤ p.2 / g := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_u) (by omega)
    have hu₁_hi : p.2 / g < p.1 / g :=
      (Nat.mul_lt_mul_left (by omega : 0 < g)).mp
        (by rwa [Nat.mul_div_cancel' hg_dvd_u, Nat.mul_div_cancel' hg_dvd_q])
    have hq₁_ge2 : 2 ≤ p.1 / g := Nat.succ_le_of_lt (lt_of_le_of_lt hu₁_lo hu₁_hi)
    have hq₁_leQ : p.1 / g ≤ Q := (Nat.div_le_self p.1 g).trans hqQ
    have hq₁_dvd_q : p.1 / g ∣ p.1 := ⟨g, by rw [mul_comm, Nat.mul_div_cancel' hg_dvd_q]⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
      hu₁_hi, Nat.coprime_div_gcd_div_gcd hg_pos⟩,
      Finset.mem_Icc.mpr ⟨hg_pos, (Nat.le_of_dvd (by omega) hg_dvd_q).trans hqQ⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq₁_ge2, hq₁_leQ⟩,
        hcop10.coprime_dvd_left hq₁_dvd_q,
        hP_div _ (Finset.mem_Icc.mpr ⟨hq₁_ge2, Nat.div_le_self p.1 g⟩) hq₁_dvd_q⟩
    · exact Finset.mem_Ico.mpr ⟨hu₁_lo, lt_of_lt_of_le hu₁_hi hq₁_leQ⟩
  have hinj : Set.InjOn g_map S_orig := fun p₁ _ p₂ _ heq ↦ by
    obtain ⟨hpair, hg_eq⟩ := Prod.mk.inj heq
    obtain ⟨hq1_eq, hu1_eq⟩ := Prod.mk.inj hpair
    refine Prod.ext ?_ ?_
    · calc
        p₁.1 = p₁.2.gcd p₁.1 * (p₁.1 / p₁.2.gcd p₁.1) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
        _ = p₂.2.gcd p₂.1 * (p₂.1 / p₂.2.gcd p₂.1) := congrArg₂ (· * ·) hg_eq hq1_eq
        _ = p₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    · calc
        p₁.2 = p₁.2.gcd p₁.1 * (p₁.2 / p₁.2.gcd p₁.1) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
        _ = p₂.2.gcd p₂.1 * (p₂.2 / p₂.2.gcd p₂.1) := congrArg₂ (· * ·) hg_eq hu1_eq
        _ = p₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hval_eq : ∀ p ∈ S_orig, (1 / (p.1 : ℝ)) * f ((p.2 : ℝ) / (p.1 : ℝ)) =
      (1 / ((g_map p).2 : ℝ)) *
        ((1 / ((g_map p).1.1 : ℝ)) * f (((g_map p).1.2 : ℝ) / ((g_map p).1.1 : ℝ))) :=
    fun p hp ↦ by
      have hu1 : 1 ≤ p.2 :=
        (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1
      have hg_pos : 1 ≤ p.2.gcd p.1 := Nat.gcd_pos_of_pos_left p.1 (by omega)
      have hg_ne : ((p.2.gcd p.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq_eq : (p.1 : ℝ) = (p.2.gcd p.1 : ℝ) * ((p.1 / p.2.gcd p.1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.2 p.1)).symm
      have hu_eq : (p.2 : ℝ) = (p.2.gcd p.1 : ℝ) * ((p.2 / p.2.gcd p.1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.2 p.1)).symm
      dsimp only [g_map]
      conv_lhs => rw [hq_eq, hu_eq, mul_div_mul_left _ _ hg_ne]
      field_simp [hg_ne]
  have hLHS : ∑ q ∈ M_orig, (1 / (q : ℝ)) * ∑ u ∈ Finset.Ico 1 q, f ((u : ℝ) / (q : ℝ)) =
      ∑ p ∈ S_orig, (1 / (p.1 : ℝ)) * f ((p.2 : ℝ) / (p.1 : ℝ)) := by
    dsimp only [S_orig]
    rw [Finset.sum_filter (s := M_orig ×ˢ Finset.Ico 1 Q), Finset.sum_product]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp only [Finset.mem_Ico, Finset.mem_filter]
    omega
  have hRHS : (∑ g ∈ Finset.Icc 1 Q, (1 / (g : ℝ))) *
        ∑ q₁ ∈ M_red, (1 / (q₁ : ℝ)) *
          ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁), f ((u₁ : ℝ) / (q₁ : ℝ)) =
      ∑ x ∈ S_red ×ˢ Finset.Icc 1 Q,
        (1 / (x.2 : ℝ)) * ((1 / (x.1.1 : ℝ)) * f ((x.1.2 : ℝ) / (x.1.1 : ℝ))) := by
    have hinner : ∑ q₁ ∈ M_red, (1 / (q₁ : ℝ)) *
          ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁), f ((u₁ : ℝ) / (q₁ : ℝ)) =
        ∑ r ∈ S_red, (1 / (r.1 : ℝ)) * f ((r.2 : ℝ) / (r.1 : ℝ)) := by
      dsimp only [S_red]
      rw [Finset.sum_filter (s := M_red ×ˢ Finset.Ico 1 Q), Finset.sum_product]
      refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
      have hqQ : q₁ ≤ Q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₁).1).2
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u₁
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [hinner, mul_comm, Finset.sum_mul_sum, Finset.sum_product]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun g _ ↦ by ring
  change ∑ q ∈ M_orig, _ ≤ (∑ g ∈ Finset.Icc 1 Q, _) * ∑ q₁ ∈ M_red, _
  rw [hLHS, hRHS, Finset.sum_congr rfl hval_eq, ← Finset.sum_image
    (f := fun x : (ℕ × ℕ) × ℕ ↦
      (1 / (x.2 : ℝ)) * ((1 / (x.1.1 : ℝ)) * f ((x.1.2 : ℝ) / (x.1.1 : ℝ)))) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity) (hf _)))
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  exact hmaps p hp

private lemma log_ten_enclosure : (1 / 2 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 4 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h10 : (10 : ℝ) ≤ Real.exp 4 := by
    refine (show (10 : ℝ) ≤ 2 ^ 4 by norm_num).trans ?_
    refine (pow_le_pow_left₀ (by positivity) h2 4).trans_eq ?_
    rw [← Real.exp_nat_mul]
    norm_num
  have hm_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half : Real.exp (1 / 2) ≤ (10 : ℝ) := by
    have hinv := one_div_le_one_div_of_le (by positivity) hm_half
    rw [one_div, Real.exp_neg, inv_inv] at hinv
    linarith
  have hl1 := Real.log_le_log (by positivity) hexp_half
  have hl2 := Real.log_le_log (by positivity) h10
  rw [Real.log_exp] at hl1 hl2
  exact ⟨hl1, hl2⟩

private lemma pow_mul_exp_neg_le {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) (n : ℕ) :
    u ^ n * Real.exp (-c * u) ≤ (Nat.factorial n : ℝ) / c ^ n := by
  have hfact := Real.pow_div_factorial_le_exp (c * u) (by positivity) n
  have hmul := mul_le_mul_of_nonneg_right hfact (Real.exp_nonneg (-(c * u)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hc_ne : c ^ n ≠ 0 := (pow_pos hc n).ne'
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := hfac_pos.ne'
  have hres := mul_le_mul_of_nonneg_left hmul
    (by positivity : (0 : ℝ) ≤ (Nat.factorial n : ℝ) / c ^ n)
  have hlhs : ((Nat.factorial n : ℝ) / c ^ n) * ((c * u) ^ n / (Nat.factorial n : ℝ) *
      Real.exp (-(c * u))) = u ^ n * Real.exp (-c * u) := by
    rw [neg_mul, mul_pow]
    field_simp [hc_ne, hfac_ne]
  rwa [hlhs, mul_one] at hres

private lemma sum_Ioc_pow_ten_reduced_le {d k t₀ : ℕ} (hd : d < 10)
    (htrans : HasSubCriticalDecimalTransfer d 28) :
    decimalTypeICutoff k ≤ 10 ^ k ∧
      ∑ q₁ ∈ Finset.Ioc (10 ^ t₀) (decimalTypeICutoff k),
        (1 / (q₁ : ℝ)) * ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
          ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖ ≤
        4 * (k : ℝ) * (40 + 400 * Real.pi) * (9 : ℝ) ^ k *
          ((392 / 405 : ℝ) ^ t₀ + (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ))) := by
  let Q := decimalTypeICutoff k
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hQ_real : (Q : ℝ) ≤ (10 : ℝ) ^ ((502 / 1000 : ℝ) * (k : ℝ)) := by
    have hfl : (Q : ℝ) ≤ (((10 ^ k : ℕ) : ℝ) ^ (502 / 1000 : ℝ)) := Nat.floor_le (by positivity)
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_comm] at hfl
  have hQ_le_10k : Q ≤ 10 ^ k := by
    have hlt : (Q : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) := by
      refine hQ_real.trans ?_
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact_mod_cast hlt
  refine ⟨hQ_le_10k, ?_⟩
  have h2_4k : Q ≤ 2 ^ (4 * k) :=
    hQ_le_10k.trans ((Nat.pow_le_pow_left (by decide : 10 ≤ 16) k).trans_eq
      (by rw [show (16 : ℕ) = 2 ^ 4 by decide, pow_mul]))
  have hcov_Q : Q ≤ 2 ^ (4 * k) * 10 ^ t₀ :=
    h2_4k.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow t₀ 10 (by decide)))
  let w : ℕ → ℝ := fun q₁ ↦ (1 / (q₁ : ℝ)) *
    ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
      ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖
  refine (sum_Ioc_le_dyadic_cover hcov_Q
    (fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).trans ?_
  have hstep : ∑ s ∈ (Finset.range (4 * k)).filter (fun s ↦ 2 ^ s * 10 ^ t₀ ≤ Q),
        ∑ q₁ ∈ Finset.Ioc (2 ^ s * 10 ^ t₀) (2 * (2 ^ s * 10 ^ t₀)), w q₁ ≤
      ∑ _s ∈ (Finset.range (4 * k)).filter (fun s ↦ 2 ^ s * 10 ^ t₀ ≤ Q),
        (40 + 400 * Real.pi) * (9 : ℝ) ^ k *
          ((392 / 405 : ℝ) ^ t₀ + (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ))) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs_le : 2 ^ s * 10 ^ t₀ ≤ Q := (Finset.mem_filter.mp hs).2
    exact dyadic_reduced_fourier_unified hd htrans (Nat.le_mul_of_pos_left _ (by positivity))
      ((show ((2 ^ s * 10 ^ t₀ : ℕ) : ℝ) ≤ (Q : ℝ) by exact_mod_cast hs_le).trans hQ_real)
  refine hstep.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ ↦ by positivity)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma exp_decay_from_m0_and_k (k : ℕ) (hk : 40000 ≤ k) :
    ((4 * (k : ℝ) + 1) *
      ((10 : ℝ) ^ (Nat.sqrt k / 100) *
          (899 / 900 : ℝ) ^ (k / (Nat.sqrt k / 100 + 2)) +
        4 * (k : ℝ) * (40 + 400 * Real.pi) *
          ((392 / 405 : ℝ) ^ (Nat.sqrt k / 100) +
            (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ))))) ≤
      (1000000000000000000000000 : ℝ) * Real.exp (-(1 / 12000 : ℝ) * Real.sqrt (k : ℝ)) := by
  set m₀ : ℕ := Nat.sqrt k / 100
  have hm0_nn : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
  have hsqrt_ge : 200 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega : 200 * 200 ≤ k)
  have hm₀_ge2 : 2 ≤ m₀ := by
    dsimp only [m₀]
    omega
  have hk_div : 5000 * m₀ ≤ k / (m₀ + 2) := by
    have h100 : 100 * m₀ ≤ Nat.sqrt k := by
      dsimp only [m₀]
      omega
    have hsq_le : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  obtain ⟨hlog_lo, hlog_hi⟩ := log_ten_enclosure
  have hexp1 : (10 : ℝ) ≤ Real.exp 4 := by
    have h := Real.exp_le_exp.mpr hlog_hi
    rwa [Real.exp_log (by positivity)] at h
  have hsmall_term : (10 : ℝ) ^ m₀ * (899 / 900 : ℝ) ^ (k / (m₀ + 2)) ≤
      Real.exp (-(13 / 405 : ℝ) * (m₀ : ℝ)) := by
    have h899 : (899 / 900 : ℝ) ≤ Real.exp (-(1 / 900 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 900 : ℝ))]
    have hp1 : (10 : ℝ) ^ m₀ ≤ Real.exp (4 * (m₀ : ℝ)) := by
      refine (pow_le_pow_left₀ (by positivity) hexp1 m₀).trans_eq ?_
      rw [← Real.exp_nat_mul]
      ring_nf
    have hp2 : (899 / 900 : ℝ) ^ (k / (m₀ + 2)) ≤ Real.exp (-5 * (m₀ : ℝ)) := by
      refine ((pow_le_pow_of_le_one (by positivity) (by norm_num) hk_div).trans
        (pow_le_pow_left₀ (by positivity) h899 _)).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      linarith
    refine (mul_le_mul hp1 hp2 (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmed_term1 : (392 / 405 : ℝ) ^ m₀ ≤ Real.exp (-(13 / 405 : ℝ) * (m₀ : ℝ)) := by
    have h392 : (392 / 405 : ℝ) ≤ Real.exp (-(13 / 405 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(13 / 405 : ℝ))]
    refine (pow_le_pow_left₀ (by positivity) h392 m₀).trans_eq ?_
    rw [← Real.exp_nat_mul]
    ring_nf
  have hmed_term2 : (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)) ≤
      Real.exp (-(13 / 405 : ℝ) * (m₀ : ℝ)) := by
    have h1 : 100 * m₀ ≤ Nat.sqrt k := by
      dsimp only [m₀]
      omega
    have hm₀_le_k : 200 * (m₀ : ℝ) ≤ (k : ℝ) :=
      by exact_mod_cast (by nlinarith [Nat.sqrt_le k] : 200 * m₀ ≤ k)
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 10)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hsqrt_le_200m0 : Real.sqrt (k : ℝ) ≤ 200 * (m₀ : ℝ) := by
    have hrem : Nat.sqrt k < 100 * (m₀ + 1) := by
      dsimp only [m₀]
      omega
    have hlt_200 : Nat.sqrt k + 1 ≤ 200 * m₀ := by omega
    have hnat : k ≤ (200 * m₀) * (200 * m₀) :=
      (Nat.lt_succ_sqrt k).le.trans (Nat.mul_le_mul hlt_200 hlt_200)
    have hk_le_sq : (k : ℝ) ≤ (200 * (m₀ : ℝ)) ^ 2 := by
      refine (show (k : ℝ) ≤ (((200 * m₀) * (200 * m₀) : ℕ) : ℝ) by exact_mod_cast hnat).trans_eq ?_
      push_cast
      ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hk_le_sq⟩
  have hk_le_m0_sq : (k : ℝ) ≤ 40000 * (m₀ : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (k : ℝ)) hsqrt_le_200m0 2
    rw [Real.sq_sqrt (Nat.cast_nonneg k)] at hsq
    linarith
  have hm0_ge1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ m₀)
  have hm0_sq_ge1 : (1 : ℝ) ≤ (m₀ : ℝ) ^ 2 := by nlinarith
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hf1 : 4 * (k : ℝ) + 1 ≤ 160001 * (m₀ : ℝ) ^ 2 := by linarith
  have hf2 : 1 + 8 * (k : ℝ) * (40 + 400 * Real.pi) ≤ 640000001 * (m₀ : ℝ) ^ 2 := by nlinarith
  have hpoly_m0 : (4 * (k : ℝ) + 1) * (1 + 8 * (k : ℝ) * (40 + 400 * Real.pi)) ≤
      103000000000000 * (m₀ : ℝ) ^ 4 := by
    refine (mul_le_mul hf1 hf2 (by positivity) (by positivity)).trans ?_
    rw [show (160001 * (m₀ : ℝ) ^ 2) * (640000001 * (m₀ : ℝ) ^ 2) =
      (160001 * 640000001 : ℝ) * (m₀ : ℝ) ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hm4_exp := pow_mul_exp_neg_le hm0_nn (by positivity : (0 : ℝ) < 6 / 405) 4
  have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by exact_mod_cast (by decide : Nat.factorial 4 = 24)
  rw [hfac4] at hm4_exp
  have hpoly_exp : (4 * (k : ℝ) + 1) * (1 + 8 * (k : ℝ) * (40 + 400 * Real.pi)) *
      Real.exp (-(6 / 405 : ℝ) * (m₀ : ℝ)) ≤ 1000000000000000000000000 := by
    refine (mul_le_mul_of_nonneg_right hpoly_m0 (by positivity)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hm4_exp (by positivity)).trans (by norm_num)
  have hmed_sum : (392 / 405 : ℝ) ^ m₀ + (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)) ≤
      2 * Real.exp (-(13 / 405 : ℝ) * (m₀ : ℝ)) := by linarith
  have hk_coef_nn : (0 : ℝ) ≤ 4 * (k : ℝ) * (40 + 400 * Real.pi) := by positivity
  have hinner_le : (10 : ℝ) ^ m₀ * (899 / 900 : ℝ) ^ (k / (m₀ + 2)) +
      4 * (k : ℝ) * (40 + 400 * Real.pi) *
        ((392 / 405 : ℝ) ^ m₀ + (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ))) ≤
      (1 + 8 * (k : ℝ) * (40 + 400 * Real.pi)) * Real.exp (-(13 / 405 : ℝ) * (m₀ : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_left hmed_sum hk_coef_nn]
  refine (mul_le_mul_of_nonneg_left hinner_le (by positivity)).trans ?_
  rw [show (4 * (k : ℝ) + 1) *
      ((1 + 8 * (k : ℝ) * (40 + 400 * Real.pi)) * Real.exp (-(13 / 405 : ℝ) * (m₀ : ℝ))) =
      ((4 * (k : ℝ) + 1) * (1 + 8 * (k : ℝ) * (40 + 400 * Real.pi)) *
        Real.exp (-(6 / 405 : ℝ) * (m₀ : ℝ))) * Real.exp (-(7 / 405 : ℝ) * (m₀ : ℝ)) by
    rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
    ring_nf]
  exact mul_le_mul hpoly_exp (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)

private lemma avg_fourier_sum_le {q : ℕ} (hq : 1 ≤ q) {g : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ u ∈ Finset.Ico 1 q, g u ≤ B) :
    (1 / (q : ℝ)) * ∑ u ∈ Finset.Ico 1 q, g u ≤ B := by
  have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have hsub_q : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hg) (by positivity)).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hsub_q hB) (by positivity)).trans_eq ?_
  field_simp [hq_ne]

private lemma full_fourier_bv_bound {d : ℕ} (hd : d < 10)
    (htrans : HasSubCriticalDecimalTransfer d 28) {k : ℕ} :
    ∑ q ∈ (Finset.Icc 1 (decimalTypeICutoff k)).filter (Nat.Coprime · 10),
      (1 / (q : ℝ)) * ∑ u ∈ Finset.Ico 1 q,
        ‖digitFourierProd 10 d k ((u : ℝ) / (q : ℝ))‖ ≤
      (2 * Real.exp 160000 + 1000000000000000000000000) * (9 : ℝ) ^ k *
        Real.exp (-(1 / 12000 : ℝ) * Real.sqrt (k : ℝ)) := by
  let Q := decimalTypeICutoff k
  set m₀ : ℕ := Nat.sqrt k / 100
  obtain ⟨hQ_le_10k, hmed_raw⟩ := sum_Ioc_pow_ten_reduced_le (k := k) (t₀ := m₀) hd htrans
  rcases lt_or_ge k 40000 with hk_small | hk_large
  · have htriv_each : ∀ q ∈ (Finset.Icc 1 Q).filter (Nat.Coprime · 10),
        (1 / (q : ℝ)) * ∑ u ∈ Finset.Ico 1 q,
          ‖digitFourierProd 10 d k ((u : ℝ) / (q : ℝ))‖ ≤ (9 : ℝ) ^ k := fun q hq ↦ by
      refine avg_fourier_sum_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1 (by positivity)
        fun u _ ↦ ?_
      simpa using norm_digitFourierProd_le hd k ((u : ℝ) / (q : ℝ))
    have hsum_triv : ∑ q ∈ (Finset.Icc 1 Q).filter (Nat.Coprime · 10),
        (1 / (q : ℝ)) * ∑ u ∈ Finset.Ico 1 q,
          ‖digitFourierProd 10 d k ((u : ℝ) / (q : ℝ))‖ ≤ (Q : ℝ) * (9 : ℝ) ^ k := by
      refine (Finset.sum_le_sum htriv_each).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ by positivity)).trans_eq ?_)
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hkR : (k : ℝ) ≤ 40000 := by exact_mod_cast hk_small.le
    have hsqrt_lt : Real.sqrt (k : ℝ) ≤ 200 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
    have hexp_lb : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 12000 : ℝ) * Real.sqrt (k : ℝ)) :=
      (show (1 / 2 : ℝ) ≤ (-(1 / 12000 : ℝ) * Real.sqrt (k : ℝ)) + 1 by linarith).trans
        (Real.add_one_le_exp _)
    have h10k : (Q : ℝ) ≤ (10 : ℝ) ^ k := by exact_mod_cast hQ_le_10k
    obtain ⟨_, hlog_hi⟩ := log_ten_enclosure
    have h10_exp : (10 : ℝ) ≤ Real.exp 4 := by
      have h := Real.exp_le_exp.mpr hlog_hi
      rwa [Real.exp_log (by positivity)] at h
    have hk_exp : (10 : ℝ) ^ k ≤ Real.exp 160000 := by
      refine (pow_le_pow_left₀ (by positivity) h10_exp k).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by linarith)
    have hQ_small : (Q : ℝ) ≤ (2 * Real.exp 160000 + 1000000000000000000000000) * (1 / 2) := by
      linarith [h10k.trans hk_exp]
    refine hsum_triv.trans ?_
    refine (mul_le_mul_of_nonneg_right hQ_small (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left hexp_lb (by positivity)
  · have hred := lowest_terms_reduction (Q := Q) (fun _ ↦ True)
      (f := fun α ↦ ‖digitFourierProd 10 d k α‖) (fun _ ↦ norm_nonneg _)
    simp only [and_true, implies_true] at hred
    let w : ℕ → ℝ := fun q₁ ↦ if q₁.Coprime 10 then (1 / (q₁ : ℝ)) *
      ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
        ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖ else 0
    have hw_nn : ∀ q₁, 0 ≤ w q₁ := fun q₁ ↦ by
      dsimp only [w]
      split_ifs
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      · exact le_rfl
    have hsplit_red : ∑ q₁ ∈ (Finset.Icc 2 Q).filter (Nat.Coprime · 10),
        (1 / (q₁ : ℝ)) * ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
          ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖ ≤
        (∑ q₁ ∈ Finset.Icc 2 (10 ^ m₀), w q₁) + ∑ q₁ ∈ Finset.Ioc (10 ^ m₀) Q, w q₁ := by
      have hlhs_w : ∑ q₁ ∈ (Finset.Icc 2 Q).filter (Nat.Coprime · 10),
          (1 / (q₁ : ℝ)) * ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
            ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖ = ∑ q₁ ∈ Finset.Icc 2 Q, w q₁ := by
        dsimp only [w]
        exact Finset.sum_filter (s := Finset.Icc 2 Q) (p := (Nat.Coprime · 10))
          (f := fun q₁ ↦ (1 / (q₁ : ℝ)) * ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
            ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖)
      rw [hlhs_w]
      have hsub : Finset.Icc 2 Q ⊆ Finset.Icc 2 (10 ^ m₀) ∪ Finset.Ioc (10 ^ m₀) Q :=
        fun q₁ hq₁ ↦ by
          rw [Finset.mem_Icc] at hq₁
          rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
          omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q₁ _ _ ↦ hw_nn q₁)).trans
        (sum_union_le_add _ _ hw_nn)
    have hsmall_sum : ∑ q₁ ∈ Finset.Icc 2 (10 ^ m₀), w q₁ ≤
        (10 : ℝ) ^ m₀ * (9 : ℝ) ^ k * (899 / 900 : ℝ) ^ (k / (m₀ + 2)) := by
      have hlog_pow : Nat.log 10 (10 ^ m₀) = m₀ := Nat.log_pow (by decide) m₀
      have heach : ∀ q₁ ∈ Finset.Icc 2 (10 ^ m₀),
          w q₁ ≤ (9 : ℝ) ^ k * (899 / 900 : ℝ) ^ (k / (m₀ + 2)) := fun q₁ hq₁ ↦ by
        obtain ⟨hq2, hq_hi⟩ := Finset.mem_Icc.mp hq₁
        dsimp only [w]
        split_ifs with hcop
        · refine (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ norm_nonneg _)) (by positivity)).trans ?_
          refine avg_fourier_sum_le (by omega) (by positivity) fun u₁ hu₁ ↦ ?_
          obtain ⟨hu1, huq⟩ := Finset.mem_Ico.mp hu₁
          have hb := norm_digitFourierProd_ten_le_of_le hd hq2 hq_hi hcop hu1 huq k
          rwa [hlog_pow] at hb
        · positivity
      refine (Finset.sum_le_sum heach).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by decide : 1 ≤ 2))
          (fun _ _ _ ↦ by positivity)).trans_eq ?_)
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, mul_assoc]
    have hmed_sum : ∑ q₁ ∈ Finset.Ioc (10 ^ m₀) Q, w q₁ ≤
        4 * (k : ℝ) * (40 + 400 * Real.pi) * (9 : ℝ) ^ k *
          ((392 / 405 : ℝ) ^ m₀ + (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ))) := by
      refine (Finset.sum_le_sum fun q₁ _ ↦ ?_).trans hmed_raw
      dsimp only [w]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hharm := harmonic_sum_Icc_le hQ_le_10k
    have hexp_fin := exp_decay_from_m0_and_k k hk_large
    have hnonneg_red : 0 ≤ ∑ q₁ ∈ (Finset.Icc 2 Q).filter (Nat.Coprime · 10),
        (1 / (q₁ : ℝ)) * ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
          ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hboth : ∑ q₁ ∈ (Finset.Icc 2 Q).filter (Nat.Coprime · 10),
        (1 / (q₁ : ℝ)) * ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
          ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖ ≤
        (10 : ℝ) ^ m₀ * (9 : ℝ) ^ k * (899 / 900 : ℝ) ^ (k / (m₀ + 2)) +
          4 * (k : ℝ) * (40 + 400 * Real.pi) * (9 : ℝ) ^ k *
            ((392 / 405 : ℝ) ^ m₀ + (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ))) := by
      linarith [hsplit_red, hsmall_sum, hmed_sum]
    have hmul_step := mul_le_mul hharm hboth hnonneg_red (by positivity)
    have hcomb : ∑ q ∈ (Finset.Icc 1 Q).filter (Nat.Coprime · 10),
        (1 / (q : ℝ)) * ∑ u ∈ Finset.Ico 1 q,
          ‖digitFourierProd 10 d k ((u : ℝ) / (q : ℝ))‖ ≤
        (9 : ℝ) ^ k * ((4 * (k : ℝ) + 1) *
          ((10 : ℝ) ^ m₀ * (899 / 900 : ℝ) ^ (k / (m₀ + 2)) +
            4 * (k : ℝ) * (40 + 400 * Real.pi) *
              ((392 / 405 : ℝ) ^ m₀ + (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ))))) :=
      hred.trans (hmul_step.trans_eq (by ring))
    refine hcomb.trans ((mul_le_mul_of_nonneg_left hexp_fin (by positivity)).trans ?_)
    have hexp_pos : (0 : ℝ) ≤ (9 : ℝ) ^ k *
        Real.exp (-(1 / 12000 : ℝ) * Real.sqrt (k : ℝ)) := by positivity
    have hc_le : (1000000000000000000000000 : ℝ) ≤
        2 * Real.exp 160000 + 1000000000000000000000000 := by
      linarith [Real.exp_pos 160000]
    linarith [mul_le_mul_of_nonneg_right hc_le hexp_pos]

private lemma sup_toNNReal_coe_le {q : ℕ} {err : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (herr : ∀ c ∈ Finset.range q, err c ≤ B) :
    ((Finset.sup (Finset.range q) (fun c ↦ Real.toNNReal (err c)) : NNReal) : ℝ) ≤ B :=
  (NNReal.coe_le_coe.mpr (Finset.sup_le fun c hc ↦ Real.toNNReal_mono (herr c hc))).trans_eq
    (Real.coe_toNNReal B hB)

/-- **Maynard (2019), Proposition 4.1 (`1 ≤ d < 10`) — Type I Bombieri–Vinogradov Equidistribution
Beyond `X ^ (1 / 2)`** (`\label{thm:rd-t1-maynard-bv-omits}`). -/
theorem omitsDigitModError_bombieri_vinogradov {d : ℕ} (hd0 : 1 ≤ d) (hd : d < 10)
    (htrans : HasSubCriticalDecimalTransfer d 28) :
    ∃ (C : ℝ) (c : ℝ), 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ q ∈ (Finset.Icc 1 (decimalTypeICutoff k)).filter (Nat.Coprime · 10),
        Finset.sup (Finset.range q) (fun c ↦ Real.toNNReal (omitsDigitModError 10 d k q c)) :
          NNReal) : ℝ) ≤
        C * (9 : ℝ) ^ k * Real.exp (-c * Real.sqrt (k : ℝ)) := by
  refine ⟨2 * Real.exp 160000 + 1000000000000000000000000, 1 / 12000, by positivity,
    by positivity, fun k _ ↦ ?_⟩
  let Q := decimalTypeICutoff k
  rw [NNReal.coe_sum]
  refine (Finset.sum_le_sum fun q hq ↦ ?_).trans (full_fourier_bv_bound hd htrans)
  obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  refine sup_toNNReal_coe_le
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) fun c _ ↦ ?_
  simpa only [digitFourierProd_def, singleDigitSum_def] using
    omitsDigitModError_le_fourier_sum (by decide) hd0 hd k hq1 c

/-- **Maynard (2019), Proposition 4.1 (`d = 0`) — Zero-Free Type I Bombieri–Vinogradov
Equidistribution Beyond `X ^ (1 / 2)`** (`\label{thm:rd-t1-maynard-bv-zero-free}`). -/
theorem strictZeroFreeModError_bombieri_vinogradov
    (htrans : HasSubCriticalDecimalTransfer 0 28) :
    ∃ (C : ℝ) (c : ℝ), 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ q ∈ (Finset.Icc 1 (decimalTypeICutoff k)).filter (Nat.Coprime · 10),
        Finset.sup (Finset.range q) (fun c ↦ Real.toNNReal (strictZeroFreeModError 10 k q c)) :
          NNReal) : ℝ) ≤
        C * (9 : ℝ) ^ k * Real.exp (-c * Real.sqrt (k : ℝ)) := by
  refine ⟨2 * Real.exp 160000 + 1000000000000000000000000, 1 / 12000, by positivity,
    by positivity, fun k hk ↦ ?_⟩
  let Q := decimalTypeICutoff k
  rw [NNReal.coe_sum]
  refine (Finset.sum_le_sum fun q hq ↦ ?_).trans (full_fourier_bv_bound (by decide) htrans)
  obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  refine sup_toNNReal_coe_le
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) fun c _ ↦ ?_
  simpa only [digitFourierProd_def, singleDigitSum_def] using
    strictZeroFreeModError_le_fourier_sum (by decide) hk hq1 c

/-- **Harman Sieve Type I Congruence Input (`1 ≤ d < 10`)**: uniform residue-map `a : ℕ → ℕ`
formulation of level-`0.502` Bombieri–Vinogradov equidistribution for `omitsDigit`
(`\label{cor:rd-t1-harman-typeI-omits}`). -/
theorem omitsDigit_harman_typeI_equidistribution {d : ℕ} (hd0 : 1 ≤ d) (hd : d < 10)
    (htrans : HasSubCriticalDecimalTransfer d 28) :
    ∃ (C : ℝ) (c : ℝ), 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ a : ℕ → ℕ,
      ∑ q ∈ (Finset.Icc 1 ⌊((10 ^ k : ℕ) : ℝ) ^ (502 / 1000 : ℝ)⌋₊).filter (Nat.Coprime · 10),
        |((((Finset.range (10 ^ k)).filter (Nat.OmitsDigit 10 d)).filter
            (fun m ↦ m % q = a q % q)).card : ℝ) -
          (((Finset.range (10 ^ k)).filter (Nat.OmitsDigit 10 d)).card : ℝ) / (q : ℝ)| ≤
        C * (9 : ℝ) ^ k * Real.exp (-c * Real.sqrt (k : ℝ)) := by
  refine ⟨2 * Real.exp 160000 + 1000000000000000000000000, 1 / 12000, by positivity,
    by positivity, fun k _ a ↦ ?_⟩
  refine (Finset.sum_le_sum fun q hq ↦ ?_).trans (full_fourier_bv_bound hd htrans)
  obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  have hfilt : ((Finset.range (10 ^ k)).filter (Nat.OmitsDigit 10 d)).filter
      (fun m ↦ m % q = a q % q) = omitsDigitModFinset 10 d k q (a q) := by
    ext m
    simp only [mem_omitsDigitModFinset, Finset.mem_filter, Finset.mem_range, and_assoc]
  have hcard : (((Finset.range (10 ^ k)).filter (Nat.OmitsDigit 10 d)).card : ℝ) = (9 : ℝ) ^ k := by
    exact_mod_cast Nat.card_filter_omitsDigit_range_pow (by decide) hd0 hd k
  have herr : |((((Finset.range (10 ^ k)).filter (Nat.OmitsDigit 10 d)).filter
      (fun m ↦ m % q = a q % q)).card : ℝ) -
        (((Finset.range (10 ^ k)).filter (Nat.OmitsDigit 10 d)).card : ℝ) / (q : ℝ)| =
      omitsDigitModError 10 d k q (a q) := by
    rw [omitsDigitModError_def, hfilt, hcard]
    simp only [hq1, ↓reduceIte]
    norm_num
  rw [herr]
  simpa only [digitFourierProd_def, singleDigitSum_def] using
    omitsDigitModError_le_fourier_sum (by decide) hd0 hd k hq1 (a q)

/-- **Harman Sieve Type I Congruence Input (`d = 0`)**: uniform residue-map `a : ℕ → ℕ`
formulation of level-`0.502` Bombieri–Vinogradov equidistribution for `k`-digit zero-free integers
(`\label{cor:rd-t1-harman-typeI-zero-free}`). -/
theorem strictZeroFree_harman_typeI_equidistribution
    (htrans : HasSubCriticalDecimalTransfer 0 28) :
    ∃ (C : ℝ) (c : ℝ), 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ a : ℕ → ℕ,
      ∑ q ∈ (Finset.Icc 1 ⌊((10 ^ k : ℕ) : ℝ) ^ (502 / 1000 : ℝ)⌋₊).filter (Nat.Coprime · 10),
        |((((Finset.Ico (10 ^ (k - 1)) (10 ^ k)).filter (Nat.OmitsDigit 10 0)).filter
            (fun m ↦ m % q = a q % q)).card : ℝ) -
          (((Finset.Ico (10 ^ (k - 1)) (10 ^ k)).filter (Nat.OmitsDigit 10 0)).card : ℝ) /
            (q : ℝ)| ≤
        C * (9 : ℝ) ^ k * Real.exp (-c * Real.sqrt (k : ℝ)) := by
  refine ⟨2 * Real.exp 160000 + 1000000000000000000000000, 1 / 12000, by positivity,
    by positivity, fun k hk a ↦ ?_⟩
  refine (Finset.sum_le_sum fun q hq ↦ ?_).trans (full_fourier_bv_bound (by decide) htrans)
  obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  have hfilt : ((Finset.Ico (10 ^ (k - 1)) (10 ^ k)).filter (Nat.OmitsDigit 10 0)).filter
      (fun m ↦ m % q = a q % q) = strictZeroFreeModFinset 10 k q (a q) := by
    ext m
    simp only [mem_strictZeroFreeModFinset, Finset.mem_filter, Finset.mem_Ico, and_assoc]
  have hcard : (((Finset.Ico (10 ^ (k - 1)) (10 ^ k)).filter (Nat.OmitsDigit 10 0)).card : ℝ) =
      (9 : ℝ) ^ k := by
    exact_mod_cast card_strictZeroFree_Ico_pow (by decide) hk
  have herr : |((((Finset.Ico (10 ^ (k - 1)) (10 ^ k)).filter (Nat.OmitsDigit 10 0)).filter
      (fun m ↦ m % q = a q % q)).card : ℝ) -
        (((Finset.Ico (10 ^ (k - 1)) (10 ^ k)).filter (Nat.OmitsDigit 10 0)).card : ℝ) / (q : ℝ)| =
      strictZeroFreeModError 10 k q (a q) := by
    rw [strictZeroFreeModError_def, hfilt, hcard]
    simp only [hq1, ↓reduceIte]
    norm_num
  rw [herr]
  simpa only [digitFourierProd_def, singleDigitSum_def] using
    strictZeroFreeModError_le_fourier_sum (by decide) hk hq1 (a q)

private lemma exp_neg_sqrt_le_div_pow {c : ℝ} (hc : 0 < c) (A : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-c * Real.sqrt (k : ℝ)) ≤
      ((Nat.factorial (2 * A) : ℝ) / c ^ (2 * A)) / (k : ℝ) ^ A := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * A) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfact := Real.pow_div_factorial_le_exp (c * Real.sqrt (k : ℝ)) (by positivity) (2 * A)
  rw [mul_pow, pow_mul (Real.sqrt (k : ℝ)) 2 A, Real.sq_sqrt hk_pos.le] at hfact
  rw [neg_mul, Real.exp_neg]
  have hinv := inv_anti₀ (by positivity) hfact
  rwa [inv_div, div_mul_eq_div_div] at hinv

/-- **Arbitrary Log-Power Bombieri–Vinogradov Corollary (`k ^ (-A)` for `1 ≤ d < 10`)**
(`\label{cor:rd-t1-maynard-bv-log-pow}`). -/
theorem omitsDigitModError_bombieri_vinogradov_log_pow {d : ℕ} (hd0 : 1 ≤ d) (hd : d < 10)
    (htrans : HasSubCriticalDecimalTransfer d 28) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ q ∈ (Finset.Icc 1 (decimalTypeICutoff k)).filter (Nat.Coprime · 10),
        Finset.sup (Finset.range q) (fun c ↦ Real.toNNReal (omitsDigitModError 10 d k q c)) :
          NNReal) : ℝ) ≤
        C * (9 : ℝ) ^ k / (k : ℝ) ^ A := by
  obtain ⟨C₀, c, hC₀, hc, hbv⟩ := omitsDigitModError_bombieri_vinogradov hd0 hd htrans
  have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * A) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨C₀ * ((Nat.factorial (2 * A) : ℝ) / c ^ (2 * A)), by positivity, fun k hk ↦ ?_⟩
  refine (hbv k hk).trans ?_
  refine (mul_le_mul_of_nonneg_left (exp_neg_sqrt_le_div_pow hc A hk) (by positivity)).trans_eq ?_
  ring

/-- **Zero-Free Arbitrary Log-Power Bombieri–Vinogradov Corollary (`k ^ (-A)` for `d = 0`)**
(`\label{cor:rd-t1-maynard-bv-zero-free-log-pow}`). -/
theorem strictZeroFreeModError_bombieri_vinogradov_log_pow
    (htrans : HasSubCriticalDecimalTransfer 0 28) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ q ∈ (Finset.Icc 1 (decimalTypeICutoff k)).filter (Nat.Coprime · 10),
        Finset.sup (Finset.range q) (fun c ↦ Real.toNNReal (strictZeroFreeModError 10 k q c)) :
          NNReal) : ℝ) ≤
        C * (9 : ℝ) ^ k / (k : ℝ) ^ A := by
  obtain ⟨C₀, c, hC₀, hc, hbv⟩ := strictZeroFreeModError_bombieri_vinogradov htrans
  have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * A) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨C₀ * ((Nat.factorial (2 * A) : ℝ) / c ^ (2 * A)), by positivity, fun k hk ↦ ?_⟩
  refine (hbv k hk).trans ?_
  refine (mul_le_mul_of_nonneg_left (exp_neg_sqrt_le_div_pow hc A hk) (by positivity)).trans_eq ?_
  ring

private lemma large_conductor_fourier_power_saving {d : ℕ} (hd : d < 10)
    (htrans : HasSubCriticalDecimalTransfer d 28) {k : ℕ} (hk : 1 ≤ k) :
    ∑ q ∈ (Finset.Ioc (10 ^ (k / 4)) (decimalTypeICutoff k)).filter
        (fun q ↦ q.Coprime 10 ∧ ∀ q₁ ∈ Finset.Icc (2 : ℕ) q, q₁ ∣ q → 10 ^ (k / 4) < q₁),
      (1 / (q : ℝ)) * ∑ u ∈ Finset.Ico 1 q,
        ‖digitFourierProd 10 d k ((u : ℝ) / (q : ℝ))‖ ≤
      (1000000000000 : ℝ) * (9 : ℝ) ^ k * (((10 ^ k : ℕ) : ℝ) ^ (-(1 / 1000 : ℝ))) := by
  let Q₀ := 10 ^ (k / 4)
  let Q := decimalTypeICutoff k
  obtain ⟨hQ_le_10k, hdy_sum⟩ := sum_Ioc_pow_ten_reduced_le (k := k) (t₀ := k / 4) hd htrans
  obtain ⟨hlog_lo, _⟩ := log_ten_enclosure
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsub_dom :
      (Finset.Ioc Q₀ Q).filter
          (fun q ↦ q.Coprime 10 ∧ ∀ q₁ ∈ Finset.Icc (2 : ℕ) q, q₁ ∣ q → Q₀ < q₁) ⊆
        (Finset.Icc (1 : ℕ) Q).filter
          (fun q ↦ q.Coprime 10 ∧ ∀ q₁ ∈ Finset.Icc (2 : ℕ) q, q₁ ∣ q → Q₀ < q₁) := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt (Finset.mem_Ioc.mp hq.1).1,
      (Finset.mem_Ioc.mp hq.1).2⟩, hq.2⟩
  have hstep_dom := Finset.sum_le_sum_of_subset_of_nonneg hsub_dom
    (f := fun q : ℕ ↦ (1 / (q : ℝ)) * ∑ u ∈ Finset.Ico 1 q,
      ‖digitFourierProd 10 d k ((u : ℝ) / (q : ℝ))‖)
    (fun _ _ _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hred := hstep_dom.trans (lowest_terms_reduction (Q := Q) (fun q₁ ↦ Q₀ < q₁)
    (f := fun α ↦ ‖digitFourierProd 10 d k α‖) (fun _ ↦ norm_nonneg _))
  let w : ℕ → ℝ := fun q₁ ↦ (1 / (q₁ : ℝ)) *
    ∑ u₁ ∈ (Finset.Ico 1 q₁).filter (Nat.Coprime · q₁),
      ‖digitFourierProd 10 d k ((u₁ : ℝ) / (q₁ : ℝ))‖
  have hred_sub : ∑ q₁ ∈ (Finset.Icc 2 Q).filter (fun q₁ ↦ q₁.Coprime 10 ∧ Q₀ < q₁), w q₁ ≤
      ∑ q₁ ∈ Finset.Ioc Q₀ Q, w q₁ :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hq₁ ↦ Finset.mem_Ioc.mpr
        ⟨(Finset.mem_filter.mp hq₁).2.2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₁).1).2⟩)
      (fun _ _ _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have h392_rpow : (392 / 405 : ℝ) ^ (k / 4) ≤ 2 * (10 : ℝ) ^ (-(2 / 1000 : ℝ) * (k : ℝ)) := by
    have h392 : (392 / 405 : ℝ) ≤ Real.exp (-(13 / 405 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(13 / 405 : ℝ))]
    have hrem : k % 4 < 4 := Nat.mod_lt k (by decide)
    have hdiv := Nat.div_add_mod k 4
    have hR : (k : ℝ) ≤ 4 * ((k / 4 : ℕ) : ℝ) + 3 := by
      exact_mod_cast (by omega : k ≤ 4 * (k / 4) + 3)
    have hm : (1 / 2 : ℝ) ≤ Real.exp (-(13 / 405 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(13 / 405 : ℝ))]
    have hexp2 : Real.exp (13 / 405) ≤ 2 := by
      have hinv := one_div_le_one_div_of_le (by positivity) hm
      rw [one_div, Real.exp_neg, inv_inv] at hinv
      linarith
    refine (pow_le_pow_left₀ (by positivity) h392 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr (show (k / 4 : ℕ) * -(13 / 405 : ℝ) ≤
        13 / 405 + -(13 / 1620 : ℝ) * (k : ℝ) by linarith)).trans ?_
    rw [Real.exp_add]
    refine mul_le_mul hexp2 ?_ (by positivity) zero_le_two
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 10)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h5_le_2 : (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)) ≤
      (10 : ℝ) ^ (-(2 / 1000 : ℝ) * (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hrpow_exp : (10 : ℝ) ^ (-(1 / 1000 : ℝ) * (k : ℝ)) ≤
      Real.exp (-(1 / 2000 : ℝ) * (k : ℝ)) := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 10)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpoly_k2 : (4 * (k : ℝ) + 1) * (4 * (k : ℝ) * (40 + 400 * Real.pi)) * 3 ≤
      100000 * (k : ℝ) ^ 2 := by nlinarith
  have hk2_exp := pow_mul_exp_neg_le hk_nn (by positivity : (0 : ℝ) < 1 / 2000) 2
  have hf2 : (Nat.factorial 2 : ℝ) = 2 := by exact_mod_cast (by decide : Nat.factorial 2 = 2)
  rw [hf2] at hk2_exp
  have hpoly_pow : (4 * (k : ℝ) + 1) * (4 * (k : ℝ) * (40 + 400 * Real.pi)) * 3 *
      (10 : ℝ) ^ (-(1 / 1000 : ℝ) * (k : ℝ)) ≤ 1000000000000 := by
    refine (mul_le_mul hpoly_k2 hrpow_exp (by positivity) (by positivity)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hk2_exp (by positivity)).trans (by norm_num)
  have hharm := harmonic_sum_Icc_le hQ_le_10k
  have hnonneg_red : 0 ≤ ∑ q₁ ∈ (Finset.Icc 2 Q).filter (fun q₁ ↦ q₁.Coprime 10 ∧ Q₀ < q₁), w q₁ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hm := mul_le_mul hharm (hred_sub.trans hdy_sum) hnonneg_red (by positivity)
  have htail_sum : (392 / 405 : ℝ) ^ (k / 4) + (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)) ≤
      3 * (10 : ℝ) ^ (-(2 / 1000 : ℝ) * (k : ℝ)) := by linarith
  have hpref_nn : (0 : ℝ) ≤
      (4 * (k : ℝ) + 1) * (4 * (k : ℝ) * (40 + 400 * Real.pi)) * (9 : ℝ) ^ k := by positivity
  have hm_reassoc : (4 * (k : ℝ) + 1) * (4 * (k : ℝ) * (40 + 400 * Real.pi) * (9 : ℝ) ^ k *
      ((392 / 405 : ℝ) ^ (k / 4) + (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ)))) =
      ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) * (40 + 400 * Real.pi)) * (9 : ℝ) ^ k) *
        ((392 / 405 : ℝ) ^ (k / 4) + (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ))) := by ring
  have hmul_tail : ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) * (40 + 400 * Real.pi)) * (9 : ℝ) ^ k) *
      ((392 / 405 : ℝ) ^ (k / 4) + (10 : ℝ) ^ (-(5 / 1000 : ℝ) * (k : ℝ))) ≤
      (4 * (k : ℝ) + 1) * (4 * (k : ℝ) * (40 + 400 * Real.pi)) * 3 *
        (9 : ℝ) ^ k * (10 : ℝ) ^ (-(2 / 1000 : ℝ) * (k : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left htail_sum hpref_nn).trans_eq ?_
    ring
  have htot1 := hred.trans ((hm.trans_eq hm_reassoc).trans hmul_tail)
  have hrpow_split : (10 : ℝ) ^ (-(2 / 1000 : ℝ) * (k : ℝ)) =
      (10 : ℝ) ^ (-(1 / 1000 : ℝ) * (k : ℝ)) * (((10 ^ k : ℕ) : ℝ) ^ (-(1 / 1000 : ℝ))) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_comm (k : ℝ), ← Real.rpow_add (by positivity)]
    congr 1
    ring
  refine htot1.trans ?_
  rw [hrpow_split, show (4 * (k : ℝ) + 1) * (4 * (k : ℝ) * (40 + 400 * Real.pi)) * 3 * (9 : ℝ) ^ k *
      ((10 : ℝ) ^ (-(1 / 1000 : ℝ) * (k : ℝ)) * (((10 ^ k : ℕ) : ℝ) ^ (-(1 / 1000 : ℝ)))) =
    ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) * (40 + 400 * Real.pi)) * 3 *
      (10 : ℝ) ^ (-(1 / 1000 : ℝ) * (k : ℝ))) *
      (9 : ℝ) ^ k * (((10 ^ k : ℕ) : ℝ) ^ (-(1 / 1000 : ℝ))) by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpoly_pow (by positivity)) (by positivity)

/-- **Large-Conductor Power-Saving Type I Distribution Beyond `X ^ (1 / 2)` (`1 ≤ d < 10`,
`θ = 502 / 1000 > 1 / 2`, `η = 1 / 1000`)** (`\label{thm:rd-t1-power-saving-omits}`). -/
theorem omitsDigitModError_large_conductor_power_saving {d : ℕ} (hd0 : 1 ≤ d) (hd : d < 10)
    (htrans : HasSubCriticalDecimalTransfer d 28) :
    ∃ (C : ℝ) (η : ℝ), 0 < C ∧ 0 < η ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ q ∈ (Finset.Ioc (10 ^ (k / 4)) (decimalTypeICutoff k)).filter
          (fun q ↦ q.Coprime 10 ∧ ∀ q₁ ∈ Finset.Icc (2 : ℕ) q, q₁ ∣ q → 10 ^ (k / 4) < q₁),
        Finset.sup (Finset.range q) (fun c ↦ Real.toNNReal (omitsDigitModError 10 d k q c)) :
          NNReal) : ℝ) ≤
        C * (9 : ℝ) ^ k * (((10 ^ k : ℕ) : ℝ) ^ (-η)) := by
  refine ⟨1000000000000, 1 / 1000, by positivity, by positivity, fun k hk ↦ ?_⟩
  let Q₀ := 10 ^ (k / 4)
  let Q := decimalTypeICutoff k
  rw [NNReal.coe_sum]
  refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
    (large_conductor_fourier_power_saving hd htrans hk)
  have hq1 : 1 ≤ q := Nat.one_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
  refine sup_toNNReal_coe_le
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) fun c _ ↦ ?_
  simpa only [digitFourierProd_def, singleDigitSum_def] using
    omitsDigitModError_le_fourier_sum (by decide) hd0 hd k hq1 c

/-- **Zero-Free Large-Conductor Power-Saving Type I Distribution Beyond `X ^ (1 / 2)` (`d = 0`,
`θ = 502 / 1000 > 1 / 2`, `η = 1 / 1000`)** (`\label{thm:rd-t1-power-saving-zero-free}`). -/
theorem strictZeroFreeModError_large_conductor_power_saving
    (htrans : HasSubCriticalDecimalTransfer 0 28) :
    ∃ (C : ℝ) (η : ℝ), 0 < C ∧ 0 < η ∧ ∀ k : ℕ, 1 ≤ k →
      ((∑ q ∈ (Finset.Ioc (10 ^ (k / 4)) (decimalTypeICutoff k)).filter
          (fun q ↦ q.Coprime 10 ∧ ∀ q₁ ∈ Finset.Icc (2 : ℕ) q, q₁ ∣ q → 10 ^ (k / 4) < q₁),
        Finset.sup (Finset.range q) (fun c ↦ Real.toNNReal (strictZeroFreeModError 10 k q c)) :
          NNReal) : ℝ) ≤
        C * (9 : ℝ) ^ k * (((10 ^ k : ℕ) : ℝ) ^ (-η)) := by
  refine ⟨1000000000000, 1 / 1000, by positivity, by positivity, fun k hk ↦ ?_⟩
  let Q₀ := 10 ^ (k / 4)
  let Q := decimalTypeICutoff k
  rw [NNReal.coe_sum]
  refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
    (large_conductor_fourier_power_saving (by decide) htrans hk)
  have hq1 : 1 ≤ q := Nat.one_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
  refine sup_toNNReal_coe_le
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) fun c _ ↦ ?_
  simpa only [digitFourierProd_def, singleDigitSum_def] using
    strictZeroFreeModError_le_fourier_sum (by decide) hk hq1 c

end Nat.RestrictedDigits.TypeICongruence
