/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.BhargavaFactorial.TrapezoidalWeight
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Vertical-Line and Critical-Strip Zero Bounds for Trapezoidal Contour Weights

This module establishes the unconditional vertical-line integral estimate along
$\mathrm{Re}(s) = -\tfrac{1}{2}$ and the unconditional critical-strip zero sum bound
for the Dedekind zeta function $\zeta_K(s)$ against the bilateral Laplace transform of
`Real.trapezoidalContourWeight`, combining zero-free regions, horizontal-band zero counts, and
exceptional Siegel-zero separation.

## Main declarations

- `NumberField.trapezoidalBandBound`: explicit zero-count envelope
  $C_{\mathrm{LO}} (\log(|d_K|) + [K : \mathbb{Q}] \log(|t| + 3))$.
- `NumberField.trapezoidalVertLineBound`: unconditional bound on the vertical contour integral
  along $\mathrm{Re}(s) = -\tfrac{1}{2}$ weighted by `Real.trapezoidalContourWeight`.
- `NumberField.tsum_criticalStrip_zero_trapezoidal_le`: unconditional bound on the critical-strip
  zero sum of $\zeta_K(s)$ weighted by `bilatLaplace (Real.trapezoidalContourWeight a b c 1)`.
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain MeasureTheory Set TauCeti TauCeti.LFunctions
open scoped BigOperators nonZeroDivisors NumberField Topology

namespace NumberField

section AnalyticAux

private lemma abs_int_cast (k : ℤ) : |(k : ℝ)| = (k.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma one_le_log_add_three (t : ℝ) : 1 ≤ Real.log (|t| + 3) :=
  (Real.log_exp 1).symm.trans_le <|
    Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg t])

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

private lemma four_le_exp_sqrt {L : ℝ} (hL : 10 ≤ L) : (4 : ℝ) ≤ Real.exp (Real.sqrt L) := by
  have h27 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : (4 : ℝ) ≤ Real.exp 3 := by
    nlinarith [pow_lt_pow_left₀ h27 (by positivity) (by norm_num : 3 ≠ 0)]
  exact h3.trans (Real.exp_le_exp.mpr (Real.le_sqrt_of_sq_le (by linarith)))

private lemma sum_Icc_succ_eq_range (a b : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc (a + 1) b, f m = ∑ i ∈ Finset.range (b - a), f (a + i + 1) :=
  (Finset.sum_bij (fun i _ ↦ a + i + 1)
    (fun _ hi ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ ⟨m - (a + 1), Finset.mem_range.mpr (by simp at hm; omega),
      by simp at hm; omega⟩) (fun _ _ ↦ rfl)).symm

private lemma sum_inv_Icc_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  rw [show Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) by ext m; simp; omega,
    Finset.sum_insert (by simp), Nat.cast_one, div_one, sum_Icc_succ_eq_range 1 M]
  have hterm : ∀ i ∈ Finset.range (M - 1), (1 : ℝ) / ((1 + i + 1 : ℕ) : ℝ) ≤
      Real.log ((i + 2 : ℕ) : ℝ) - Real.log ((i + 1 : ℕ) : ℝ) := fun i _ ↦ by
    set k : ℝ := ((i + 2 : ℕ) : ℝ); have hk : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr (by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < k - 1) (by linarith))
    rw [Real.log_div (by linarith) (by linarith),
      show (k - 1) / k - 1 = -(1 / k) by field_simp; ring] at hlog
    rw [show ((1 + i + 1 : ℕ) : ℝ) = k by push_cast [k]; ring,
      show ((i + 1 : ℕ) : ℝ) = k - 1 by push_cast [k]; ring]; linarith
  have htele := Finset.sum_range_sub (fun i : ℕ ↦ Real.log ((i + 1 : ℕ) : ℝ)) (M - 1)
  simp_rw [add_assoc, one_add_one_eq_two] at htele
  rw [show (M - 1 + 1 : ℕ) = M by omega, Nat.cast_one, Real.log_one, sub_zero] at htele
  linarith [(Finset.sum_le_sum hterm).trans_eq htele]

private lemma log_add_two_div_sq_le {m : ℕ} (hm : 2 ≤ m) :
    Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 2 ≤
      (Real.log ((m : ℝ) - 1) + 4) / ((m : ℝ) - 1) - (Real.log (m : ℝ) + 4) / (m : ℝ) := by
  set x : ℝ := (m : ℝ); have hx2 : (2 : ℝ) ≤ x := Nat.ofNat_le_cast.mpr hm
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hx_step : x * (Real.log x - Real.log (x - 1)) ≤ 2 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx0 hx1)
    rw [Real.log_div hx0.ne' hx1.ne', show x / (x - 1) - 1 = 1 / (x - 1) by field_simp; ring]
      at hlog
    exact (mul_le_mul_of_nonneg_left hlog hx0.le).trans
      (by rw [mul_one_div, div_le_iff₀ hx1]; linarith)
  have hlog2 : Real.log (x + 2) - Real.log x ≤ 1 := by
    rw [← Real.log_div (by linarith) hx0.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos (by linarith) hx0)).trans
      (by rw [div_sub_one hx0.ne', div_le_one hx0]; linarith)
  have hnum : Real.log (x + 2) ≤ x * (Real.log (x - 1) + 4) - (x - 1) * (Real.log x + 4) := by
    linarith [show x * (Real.log (x - 1) + 4) - (x - 1) * (Real.log x + 4) =
      Real.log x + 4 - x * (Real.log x - Real.log (x - 1)) by ring]
  exact ((div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (mul_pos hx0 hx1)
    (by nlinarith)).trans (div_le_div_of_nonneg_right hnum (mul_pos hx0 hx1).le)).trans_eq
    (by field_simp)

private lemma sum_log_add_two_div_sq_le {M₀ M₁ : ℕ} (hM₀ : 1 ≤ M₀) :
    ∑ m ∈ Finset.Icc (M₀ + 1) M₁, Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 2 ≤
      (Real.log (M₀ : ℝ) + 4) / (M₀ : ℝ) := by
  by_cases hle : M₀ ≤ M₁
  · rw [sum_Icc_succ_eq_range M₀ M₁]
    let g : ℕ → ℝ := fun i ↦ (Real.log ((M₀ + i : ℕ) : ℝ) + 4) / ((M₀ + i : ℕ) : ℝ)
    have hterm : ∀ i ∈ Finset.range (M₁ - M₀), Real.log (((M₀ + i + 1 : ℕ) : ℝ) + 2) /
        ((M₀ + i + 1 : ℕ) : ℝ) ^ 2 ≤ g i - g (i + 1) := fun i _ ↦ by
      have hlt := log_add_two_div_sq_le (by omega : 2 ≤ M₀ + i + 1)
      rwa [show (((M₀ + i + 1 : ℕ) : ℝ) - 1) = ((M₀ + i : ℕ) : ℝ) by push_cast; ring,
        show ((M₀ + i + 1 : ℕ) : ℝ) = ((M₀ + (i + 1) : ℕ) : ℝ) by push_cast; ring] at hlt
    have hgnn : 0 ≤ g (M₁ - M₀) := div_nonneg
      (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ M₀ + (M₁ - M₀)))])
      (by positivity)
    exact (((Finset.sum_le_sum hterm).trans_eq (Finset.sum_range_sub' g (M₁ - M₀))).trans
      (sub_le_self _ hgnn)).trans_eq (by simp [g])
  · push Not at hle; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hM₀)]) (by positivity)

private lemma log_abs_add_three_div_one_add_sq_le (t : ℝ) :
    Real.log (|t| + 3) / (1 + t ^ 2) ≤ 8 * (1 + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
  have h1t2 : 0 < 1 + t ^ 2 := by positivity
  have hrpow : (|t| + 3) ^ (1 / 4 : ℝ) ≤ 2 * (1 + t ^ 2) ^ (1 / 4 : ℝ) :=
    ((Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (|t| - 1), sq_abs t] :
      |t| + 3 ≤ 16 * (1 + t ^ 2)) (by norm_num)).trans_eq
      (Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) h1t2.le)).trans
      (mul_le_mul_of_nonneg_right (by
        rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 4),
          ← Real.rpow_mul (by norm_num)]; norm_num) (by positivity))
  have hlog : Real.log (|t| + 3) ≤ 8 * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
    rw [show Real.log (|t| + 3) = 4 * Real.log ((|t| + 3) ^ (1 / 4 : ℝ)) by
      rw [Real.log_rpow (by positivity)]; ring]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (|t| + 3) ^ (1 / 4 : ℝ))]
  have hdiv : (1 + t ^ 2) ^ (1 / 4 : ℝ) / (1 + t ^ 2) =
      (1 + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
    rw [Real.norm_eq_abs, sq_abs]; nth_rw 2 [← Real.rpow_one (1 + t ^ 2)]
    rw [← Real.rpow_sub h1t2]; congr 1; norm_num
  exact (div_le_div_of_nonneg_right hlog h1t2.le).trans_eq (by rw [← hdiv]; ring)

private lemma finrank_le_three_mul_max_log_discr (K : Type*) [Field K] [NumberField K] :
    (Module.finrank ℚ K : ℝ) ≤ 3 * max (Real.log |(NumberField.discr K : ℝ)|) 1 := by
  by_cases hK : Module.finrank ℚ K = 1
  · rw [hK, Nat.cast_one]; linarith [le_max_right (Real.log |(NumberField.discr K : ℝ)|) 1]
  · have hK1 : 1 < Module.finrank ℚ K := by have := Module.finrank_pos (R := ℚ) (M := K); omega
    exact (abs_int_cast _ ▸ TauCeti.ClassFieldTheory.finrank_le_three_mul_log_natAbs_discr
      hK1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))

end AnalyticAux

section BandAndZeroBounds

local notation "trivChar " K =>
  (1 : GlobalNumberFields.RayClassCharacter (GlobalNumberFields.Modulus.one K))

private def dLog (K : Type) [Field K] [NumberField K] : ℝ :=
  max (Real.log |(NumberField.discr K : ℝ)|) 1

private lemma dLog_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ dLog K :=
  zero_le_one.trans (le_max_right _ _)

/-- Zero-density envelope for horizontal bands of height `1` at imaginary height `t`. -/
@[expose] def trapezoidalBandBound (K : Type) [Field K] [NumberField K] (C_LO t : ℝ) : ℝ :=
  C_LO * (Real.log ((NumberField.discr K).natAbs * Ideal.absNorm
    (PrimitiveRayClassCharacter.of (trivChar K)).conductor.finitePart : ℝ) +
    (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))

private lemma trapezoidalBandBound_le {K : Type} [Field K] [NumberField K] {C_LO t : ℝ}
    (hC : 0 ≤ C_LO) :
    trapezoidalBandBound K C_LO t ≤ 4 * C_LO * dLog K * Real.log (|t| + 3) := by
  rw [trapezoidalBandBound]; simp only [PrimitiveRayClassCharacter.of_one,
    PrimitiveRayClassCharacter.conductor_one, GlobalNumberFields.Modulus.one_finitePart,
    Ideal.absNorm_top, Nat.cast_one, mul_one, ← abs_int_cast]
  have h1 := (le_max_left (Real.log |(NumberField.discr K : ℝ)|) 1).trans
    (le_mul_of_one_le_right (dLog_nonneg K) (one_le_log_add_three t))
  have h2 := mul_le_mul_of_nonneg_right (finrank_le_three_mul_max_log_discr K)
    (by linarith [one_le_log_add_three t])
  dsimp only [dLog]; nlinarith

private lemma sum_analyticOrderNatAt_band_le {K : Type} [Field K] [NumberField K]
    {C_LO : ℝ} (hC_LO : 0 < C_LO)
    (hband : ∀ t : ℝ,
      (rayClassBandZeroCount (trivChar K) t 1 : ℝ) ≤ trapezoidalBandBound K C_LO t)
    (k : ℤ) (s : Finset ℂ) (hs : ∀ ρ ∈ s, ρ ∈ criticalHorizontalBand (k : ℝ) 1) :
    ∑ ρ ∈ s, (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) ≤
      4 * C_LO * dLog K * Real.log (((1 + k.natAbs : ℕ) : ℝ) + 2) := by
  classical
  set m : ℕ := 1 + k.natAbs; have hmero := (meromorphicNFOn_dedekindZetaC K).meromorphicOn
  have hfin := TauCeti.zeroCount_support_finite (MeromorphicOn.divisor_finite_inter_support
    (f := dedekindZetaC K) (isBounded_zeroBox 0 (|(k : ℝ)| + 1)) (subset_univ _))
  set F := hfin.toFinset.filter (fun ρ ↦ ρ ∈ criticalHorizontalBand (k : ℝ) 1)
  have hana_of : ∀ ρ ∈ criticalHorizontalBand (k : ℝ) 1, AnalyticAt ℂ (dedekindZetaC K) ρ :=
    fun ρ hρ ↦ heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.1 K ρ fun h ↦ by
      have := (mem_criticalHorizontalBand_iff _ _ _).mp hρ; rw [h] at this; norm_num at this
  have hbox (ρ : ℂ) (hρ : ρ ∈ criticalHorizontalBand (k : ℝ) 1) :
      ρ ∈ zeroBox 0 (|(k : ℝ)| + 1) :=
    have hb := (mem_criticalHorizontalBand_iff _ _ _).mp hρ
    (mem_zeroBox_iff _ _ _).mpr ⟨hb.1.le, hb.2.1.le, by linarith [abs_sub_abs_le_abs_sub ρ.im k]⟩
  set s' := s.filter (fun ρ ↦ analyticOrderNatAt (dedekindZetaC K) ρ ≠ 0)
  have hs'_sub : s' ⊆ F := fun ρ hρ ↦ by
    obtain ⟨hρs, hord0⟩ := Finset.mem_filter.mp hρ
    refine Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hbox ρ (hs ρ hρs), ?_⟩, hs ρ hρs⟩
    rwa [Function.mem_support, hmero.divisor_eq_analyticOrderNatAt (hana_of ρ (hs ρ hρs))
      (Set.mem_univ ρ), Int.toNat_natCast]
  have hs_eq : ∑ ρ ∈ s, (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) =
      ∑ ρ ∈ s', ((MeromorphicOn.divisor (dedekindZetaC K) Set.univ ρ).toNat : ℝ) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ρ hρ ↦ by
      by_cases hord : analyticOrderNatAt (dedekindZetaC K) ρ = 0
      · simp [hord]
      · simp [hord, hmero.divisor_eq_analyticOrderNatAt (hana_of ρ (hs ρ hρ)) (Set.mem_univ ρ)]
  have hcount_eq : ∑ ρ ∈ F, ((MeromorphicOn.divisor (dedekindZetaC K) Set.univ ρ).toNat : ℝ) =
      (rayClassBandZeroCount (trivChar K) (k : ℝ) 1 : ℝ) := by
    rw [← Nat.cast_sum, rayClassBandZeroCount_def, rayClassHeckeL_one, TauCeti.zeroCount_def]
    exact congrArg Nat.cast (finsum_mem_eq_sum_of_subset _ (fun ρ hρ ↦ Finset.mem_filter.mpr
      ⟨hfin.mem_toFinset.mpr ⟨hbox ρ hρ.1, hρ.2⟩, hρ.1⟩)
      (fun _ hρ ↦ (Finset.mem_filter.mp hρ).2)).symm
  have hcount_bd : (rayClassBandZeroCount (trivChar K) (k : ℝ) 1 : ℝ) ≤
      4 * C_LO * dLog K * Real.log ((m : ℝ) + 2) := by
    have hbd := (hband (k : ℝ)).trans (trapezoidalBandBound_le hC_LO.le)
    rwa [abs_int_cast, show (k.natAbs : ℝ) + 3 = (m : ℝ) + 2 by push_cast [m]; ring] at hbd
  exact hs_eq ▸ (Finset.sum_le_sum_of_subset_of_nonneg hs'_sub
    fun _ _ _ ↦ by positivity).trans (hcount_eq ▸ hcount_bd)

private lemma band_mul_L_le_norm {k : ℤ} {ρ : ℂ} {L' : ℝ} (hL' : 0 ≤ L') (hk3 : 3 ≤ k.natAbs)
    (hband : ρ ∈ criticalHorizontalBand (k : ℝ) 1) :
    ((1 + k.natAbs : ℕ) : ℝ) * L' / 2 ≤ ‖-ρ * (L' : ℂ)‖ := by
  have hb := (mem_criticalHorizontalBand_iff _ _ _).mp hband
  have h1 := abs_sub_abs_le_abs_sub (k : ℝ) ρ.im; rw [abs_sub_comm, abs_int_cast] at h1
  have him : ((1 + k.natAbs : ℕ) : ℝ) / 2 ≤ |ρ.im| := by
    have : ((1 + k.natAbs : ℕ) : ℝ) = 1 + (k.natAbs : ℝ) := by push_cast; rfl
    have : (3 : ℝ) ≤ (k.natAbs : ℝ) := Nat.ofNat_le_cast.mpr hk3
    linarith [hb.2.2]
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hL']
  nlinarith [Complex.abs_im_le_norm ρ]

private lemma norm_bilatLaplace_trapW_band_le_low {a b c d L' : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1) (hL' : 1 ≤ L') (k : ℤ) {ρ : ℂ}
    (hcs : ρ ∈ criticalStrip) (hband : ρ ∈ criticalHorizontalBand (k : ℝ) 1) :
    L' * ‖bilatLaplace (Real.trapezoidalContourWeight a b c d) (-ρ * (L' : ℂ))‖ ≤
      4 * L' * Real.exp (ρ.re * L') / ((1 + k.natAbs : ℕ) : ℝ) := by
  set m : ℕ := 1 + k.natAbs; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL'_pos : 0 < L' := by linarith
  have hre_pos : 0 < ρ.re := (mem_criticalStrip_iff _).mp hcs |>.1
  have hM_eq : Real.exp (max (-(-ρ * (L' : ℂ))).re 0) = Real.exp (ρ.re * L') := by
    rw [show (-(-ρ * (L' : ℂ))).re = ρ.re * L' by simp, max_eq_left (by positivity)]
  rcases le_or_gt k.natAbs 2 with hk2 | hk3
  · have hm4 : (m : ℝ) ≤ 4 := Nat.cast_le.mpr (by dsimp [m]; omega)
    calc L' * ‖bilatLaplace (Real.trapezoidalContourWeight a b c d) (-ρ * (L' : ℂ))‖
        ≤ L' * Real.exp (ρ.re * L') :=
          mul_le_mul_of_nonneg_left
            (hM_eq ▸ Real.norm_bilatLaplace_trapezoidalContourWeight_le ha0 hab hcd hd1 _)
            hL'_pos.le
      _ = L' * Real.exp (ρ.re * L') * (m : ℝ) / (m : ℝ) := by field_simp [hm_pos.ne']
      _ ≤ 4 * L' * Real.exp (ρ.re * L') / (m : ℝ) := div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hm4 (by positivity)).trans_eq (by ring)) hm_pos.le
  · have hnorm_s := band_mul_L_le_norm hL'_pos.le hk3 hband
    have hmL_pos : 0 < (m : ℝ) * L' / 2 := by positivity
    have hs_ne : -ρ * (L' : ℂ) ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hmL_pos hnorm_s).ne'
    calc L' * ‖bilatLaplace (Real.trapezoidalContourWeight a b c d) (-ρ * (L' : ℂ))‖
        ≤ L' * (2 * Real.exp (ρ.re * L') / ((m : ℝ) * L' / 2)) :=
          mul_le_mul_of_nonneg_left
            ((hM_eq ▸ Real.norm_bilatLaplace_trapezoidalContourWeight_le_div ha0 hab hbc hcd hd1
              hs_ne).trans (div_le_div_of_nonneg_left (by positivity) hmL_pos hnorm_s)) hL'_pos.le
      _ = 4 * 1 * Real.exp (ρ.re * L') / (m : ℝ) := by
          field_simp [hL'_pos.ne', hm_pos.ne']; norm_num
      _ ≤ 4 * L' * Real.exp (ρ.re * L') / (m : ℝ) := by gcongr

private lemma norm_bilatLaplace_trapW_band_le_high {a b c d L' : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1) (hL' : 1 ≤ L') {k : ℤ} (hk3 : 3 ≤ k.natAbs)
    {ρ : ℂ} (hcs : ρ ∈ criticalStrip) (hband : ρ ∈ criticalHorizontalBand (k : ℝ) 1) :
    L' * ‖bilatLaplace (Real.trapezoidalContourWeight a b c d) (-ρ * (L' : ℂ))‖ ≤
      4 * (2 / (b - a) + 2 / (d - c)) * Real.exp (ρ.re * L') /
        (L' * ((1 + k.natAbs : ℕ) : ℝ) ^ 2) := by
  set m : ℕ := 1 + k.natAbs; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL'_pos : 0 < L' := by linarith
  have hre_pos : 0 < ρ.re := (mem_criticalStrip_iff _).mp hcs |>.1
  have hM_eq : Real.exp (max (-(-ρ * (L' : ℂ))).re 0) = Real.exp (ρ.re * L') := by
    rw [show (-(-ρ * (L' : ℂ))).re = ρ.re * L' by simp, max_eq_left (by positivity)]
  have hnorm_s := band_mul_L_le_norm hL'_pos.le hk3 hband
  have hmL_pos : 0 < (m : ℝ) * L' / 2 := by positivity
  have hs_ne : -ρ * (L' : ℂ) ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hmL_pos hnorm_s).ne'
  refine (mul_le_mul_of_nonneg_left
    ((hM_eq ▸ Real.norm_bilatLaplace_trapezoidalContourWeight_le_div_sq ha0 hab hbc hcd
      hd1 hs_ne).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hmL_pos.le hnorm_s 2))) hL'_pos.le).trans_eq ?_
  field_simp [hL'_pos.ne', hm_pos.ne']; ring

private noncomputable def vTail : ℝ := ∫ t : ℝ, (1 + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)

private lemma vTail_nonneg : 0 ≤ vTail := MeasureTheory.integral_nonneg fun _ ↦ by positivity

/-- Unconditional bound on the vertical contour integral along `Re(s) = -1/2` weighted by
`Real.trapezoidalContourWeight`. -/
theorem trapezoidalVertLineBound {K : Type} [Field K] [NumberField K] {C_LO : ℝ}
    (hC_LO : 0 < C_LO) (hleft : ∀ t : ℝ, ‖-(deriv (rayClassHeckeL (trivChar K))
      (-1 / 2 + (t : ℂ) * Complex.I) / rayClassHeckeL (trivChar K)
      (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤ trapezoidalBandBound K C_LO t)
    {a b c L L' : ℝ} (ha0 : 0 < a) (hab : a < b) (hbc : b < c) (hc1 : c < 1)
    (hramp : 2 / (b - a) + 2 / (1 - c) ≤ 9 * L ^ 3) (hL : 10 ≤ L) (hLL' : L ≤ L') :
    L' * ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
      (-(deriv (rayClassHeckeL (trivChar K)) (-1 / 2 + (t : ℂ) * Complex.I) /
          rayClassHeckeL (trivChar K) (-1 / 2 + (t : ℂ) * Complex.I))) *
        bilatLaplace (Real.trapezoidalContourWeight a b c 1)
          (-(-1 / 2 + (t : ℂ) * Complex.I) * (L' : ℂ))‖ ≤
      (27648 * C_LO * (∫ t : ℝ, (1 + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) *
        max (Real.log |(NumberField.discr K : ℝ)|) 1) * (Real.exp L / L ^ 2) := by
  change L' * _ ≤ (27648 * C_LO * vTail * dLog K) * (Real.exp L / L ^ 2)
  have hLK_nn := dLog_nonneg K; have hL_pos : 0 < L := by linarith
  have hL'_pos : 0 < L' := by linarith
  set vertTerm : ℝ → ℂ := fun t ↦
    (-(deriv (rayClassHeckeL (trivChar K)) (-1 / 2 + (t : ℂ) * Complex.I) /
        rayClassHeckeL (trivChar K) (-1 / 2 + (t : ℂ) * Complex.I))) *
      bilatLaplace (Real.trapezoidalContourWeight a b c 1)
        (-(-1 / 2 + (t : ℂ) * Complex.I) * (L' : ℂ))
  have hbd : ∀ t : ℝ, ‖vertTerm t‖ ≤
      1152 * C_LO * dLog K * (L ^ 3 / L' ^ 2) * (1 + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := fun t ↦ by
    set s_t : ℂ := -(-1 / 2 + (t : ℂ) * Complex.I) * (L' : ℂ)
    have hs_re : s_t.re = L' / 2 := by simp [s_t]; ring
    have hs_im : s_t.im = -(L' * t) := by simp [s_t]; ring
    have hlap_bd : ‖bilatLaplace (Real.trapezoidalContourWeight a b c 1) s_t‖ ≤
        36 * L ^ 3 / (L' ^ 2 * (1 + t ^ 2)) :=
      (Real.norm_bilatLaplace_trapezoidalContourWeight_le_div_sq ha0.le hab hbc hc1 le_rfl
        fun h ↦ by simp [h] at hs_re; linarith).trans (by
        rw [show Real.exp (max (-s_t).re 0) = 1 by
          rw [Complex.neg_re, hs_re, max_eq_right (by linarith), Real.exp_zero], mul_one]
        exact (div_le_div₀ (by positivity) hramp (by positivity) (by
          rw [Complex.sq_norm, Complex.normSq_apply, hs_re, hs_im]
          nlinarith [sq_nonneg (L' * t)] : (L' ^ 2 / 4) * (1 + t ^ 2) ≤ ‖s_t‖ ^ 2)).trans_eq
          (by field_simp; ring))
    have hnorm_t : (1 + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) = (1 + t ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
      rw [Real.norm_eq_abs, sq_abs]
    dsimp only [vertTerm]; rw [norm_mul, hnorm_t]
    exact ((mul_le_mul ((hleft t).trans (trapezoidalBandBound_le hC_LO.le)) hlap_bd
      (norm_nonneg _) (mul_nonneg (by positivity)
        (Real.log_nonneg (by linarith [abs_nonneg t])))).trans_eq
      (by field_simp [hL'_pos.ne']; ring :
        4 * C_LO * dLog K * Real.log (|t| + 3) * (36 * L ^ 3 / (L' ^ 2 * (1 + t ^ 2))) =
          144 * C_LO * dLog K * (L ^ 3 / L' ^ 2) * (Real.log (|t| + 3) / (1 + t ^ 2)))).trans
      ((mul_le_mul_of_nonneg_left (log_abs_add_three_div_one_add_sq_le t)
        (mul_nonneg (mul_nonneg (by positivity) hLK_nn) (by positivity))).trans_eq
        (by simp [Real.norm_eq_abs]; ring))
  have hint_norm : ‖∫ t : ℝ, vertTerm t‖ ≤
      1152 * C_LO * dLog K * (L ^ 3 / L' ^ 2) * vTail :=
    (MeasureTheory.norm_integral_le_of_norm_le ((integrable_rpow_neg_one_add_norm_sq (E := ℝ)
      (μ := MeasureTheory.volume) (by norm_num)).const_mul _)
      (Eventually.of_forall hbd)).trans_eq (MeasureTheory.integral_const_mul _ _)
  have hpi : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hL4 : L ^ 2 ≤ 24 * (Real.exp L / L ^ 2) := by
    have h4 := pow_div_factorial_le_exp hL_pos.le 4
    rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num, div_le_iff₀ (by norm_num)] at h4
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith [show L ^ 2 * L ^ 2 = L ^ 4 by ring]
  have hLL'_div : L ^ 3 / L' ≤ L ^ 2 := (div_le_iff₀ hL'_pos).mpr (by nlinarith [sq_nonneg L])
  have hCnn : 0 ≤ 1152 * C_LO * vTail * dLog K :=
    mul_nonneg (mul_nonneg (by positivity) vTail_nonneg) hLK_nn
  rw [norm_mul]
  calc L' * (‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ * ‖∫ t : ℝ, vertTerm t‖)
      ≤ L' * (1 * (1152 * C_LO * dLog K * (L ^ 3 / L' ^ 2) * vTail)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpi hint_norm (norm_nonneg _) zero_le_one) hL'_pos.le
    _ = 1152 * C_LO * vTail * dLog K * (L ^ 3 / L') := by field_simp [hL'_pos.ne']
    _ ≤ 1152 * C_LO * vTail * dLog K * L ^ 2 := mul_le_mul_of_nonneg_left hLL'_div hCnn
    _ ≤ 1152 * C_LO * vTail * dLog K * (24 * (Real.exp L / L ^ 2)) :=
        mul_le_mul_of_nonneg_left hL4 hCnn
    _ = (27648 * C_LO * vTail * dLog K) * (Real.exp L / L ^ 2) := by ring

private lemma exists_exc_zero_sum_le {K : Type} [Field K] [NumberField K]
    (exc : Option (GlobalNumberFields.RayClassCharacter (GlobalNumberFields.Modulus.one K) × ℝ))
    (hexc_lt : ∀ χ₁ β₁, exc = some (χ₁, β₁) → β₁ < 1) :
    ∃ C_exc ≥ (0 : ℝ), ∀ (S_exc : Finset ℂ) {a b c L L' : ℝ},
      (∀ ρ ∈ S_exc, ρ ∈ criticalStrip ∧ exc = some (trivChar K, ρ.re) ∧ ρ.im = 0) →
      0 < a → a < b → b < c → c < 1 → 1 ≤ L → L ≤ L' → L' ≤ L + 1 →
      ∑ ρ ∈ S_exc, L' * ((analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) *
          ‖bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-ρ * (L' : ℂ))‖) ≤
        C_exc * (Real.exp L / L ^ 2) := by
  classical
  rcases exc with _ | ⟨χ₁, β₁⟩
  · refine ⟨0, le_rfl, fun S_exc {a b c L L'} hS _ _ _ _ _ _ _ ↦ ?_⟩
    have hempty : S_exc = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ρ hρ ↦ by
      have := (hS ρ hρ).2.1; simp at this
    rw [hempty, Finset.sum_empty, zero_mul]
  · by_cases hχβ : (χ₁ = trivChar K) ∧ 0 < β₁
    · have hβ_pos : 0 < β₁ := hχβ.2; have hβ_lt1 : β₁ < 1 := hexc_lt χ₁ β₁ rfl
      refine ⟨12 * (analyticOrderNatAt (dedekindZetaC K) (β₁ : ℂ) : ℝ) * Real.exp 1 /
        (1 - β₁) ^ 3, by have : 0 < 1 - β₁ := sub_pos.mpr hβ_lt1; positivity,
        fun S_exc {a b c L L'} hS ha0 hab hbc hc1 hL1 hLL' hL'1 ↦ ?_⟩
      have hL_pos : 0 < L := by linarith
      have hL'_pos : 0 < L' := by linarith
      have hsub : S_exc ⊆ {(β₁ : ℂ)} := fun ρ hρ ↦ by
        obtain ⟨_, h1, h2⟩ := hS ρ hρ
        exact Finset.mem_singleton.mpr (Complex.ext (Prod.mk.inj (Option.some.inj h1)).2.symm h2)
      have hlap : ‖bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-(β₁ : ℂ) * (L' : ℂ))‖ ≤
          Real.exp (β₁ * L') := by
        have h := Real.norm_bilatLaplace_trapezoidalContourWeight_le ha0.le hab hc1 le_rfl
          (-(β₁ : ℂ) * (L' : ℂ))
        rwa [show (-(-(β₁ : ℂ) * (L' : ℂ))).re = β₁ * L' by simp,
          max_eq_left (mul_nonneg hβ_pos.le hL'_pos.le)] at h
      have hexp_L : Real.exp (β₁ * L') ≤ Real.exp 1 * Real.exp (β₁ * L) := by
        calc Real.exp (β₁ * L') ≤ Real.exp (β₁ * (L + 1)) := Real.exp_le_exp.mpr (by nlinarith)
          _ = Real.exp β₁ * Real.exp (β₁ * L) := by rw [mul_add, mul_one, Real.exp_add, mul_comm]
          _ ≤ Real.exp 1 * Real.exp (β₁ * L) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hβ_lt1.le) (Real.exp_nonneg _)
      have hpow3 : L ^ 3 * Real.exp (-(1 - β₁) * L) ≤ 6 / (1 - β₁) ^ 3 := by
        have h3 := exp_neg_mul_pow_le (sub_pos.mpr hβ_lt1) hL_pos.le 3
        rwa [show (Nat.factorial 3 : ℝ) = 6 by norm_num] at h3
      have hsing : L' * ((analyticOrderNatAt (dedekindZetaC K) (β₁ : ℂ) : ℝ) *
          ‖bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-(β₁ : ℂ) * (L' : ℂ))‖) ≤
          (12 * (analyticOrderNatAt (dedekindZetaC K) (β₁ : ℂ) : ℝ) * Real.exp 1 /
            (1 - β₁) ^ 3) * (Real.exp L / L ^ 2) := by
        have hexp_fac : Real.exp (β₁ * L) = Real.exp (-(1 - β₁) * L) * Real.exp L := by
          rw [← Real.exp_add]; congr 1; ring
        calc L' * ((analyticOrderNatAt (dedekindZetaC K) (β₁ : ℂ) : ℝ) *
              ‖bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-(β₁ : ℂ) * (L' : ℂ))‖)
            ≤ (2 * L) * ((analyticOrderNatAt (dedekindZetaC K) (β₁ : ℂ) : ℝ) *
                (Real.exp 1 * Real.exp (β₁ * L))) :=
              mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (hlap.trans hexp_L)
                (Nat.cast_nonneg _)) (by positivity) (by positivity)
          _ = 2 * (analyticOrderNatAt (dedekindZetaC K) (β₁ : ℂ) : ℝ) * Real.exp 1 *
                (L ^ 3 * Real.exp (-(1 - β₁) * L)) * (Real.exp L / L ^ 2) := by
              rw [hexp_fac]; field_simp [hL_pos.ne']
          _ ≤ 2 * (analyticOrderNatAt (dedekindZetaC K) (β₁ : ℂ) : ℝ) * Real.exp 1 *
                (6 / (1 - β₁) ^ 3) * (Real.exp L / L ^ 2) := by gcongr
          _ = _ := by ring
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (by simpa using hsing)
    · refine ⟨0, le_rfl, fun S_exc {a b c L L'} hS _ _ _ _ _ _ _ ↦ ?_⟩
      have hempty : S_exc = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ρ hρ ↦ by
        obtain ⟨hcs, h1, _⟩ := hS ρ hρ
        have hp := Prod.mk.inj (Option.some.inj h1)
        exact hχβ ⟨hp.1, hp.2 ▸ (mem_criticalStrip_iff ρ).mp hcs |>.1⟩
      rw [hempty, Finset.sum_empty, zero_mul]

private lemma low_band_zero_term_le {K : Type} [Field K] [NumberField K]
    {c_ZFR : ℝ} (hc_ZFR : 0 < c_ZFR) {a b c L L' : ℝ} (ha0 : 0 < a) (hab : a < b) (hbc : b < c)
    (hc1 : c < 1) (hL10 : 10 ≤ L)
    (hLQ : (Real.log (modulusAnalyticConductor K (GlobalNumberFields.Modulus.one K) : ℝ)) ^ 2 ≤ L)
    (hLL' : L ≤ L') (hL'1 : L' ≤ L + 1) (k : ℤ)
    (hm_le : 1 + k.natAbs ≤ ⌊Real.exp (Real.sqrt L)⌋₊) {ρ : ℂ} (hcs : ρ ∈ criticalStrip)
    (hband : ρ ∈ criticalHorizontalBand (k : ℝ) 1)
    (hzfr_ρ : c_ZFR / Real.log ((modulusAnalyticConductor K
      (GlobalNumberFields.Modulus.one K) : ℝ) * (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re) :
    L' * ‖bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-ρ * (L' : ℂ))‖ ≤ 4 * L' *
      (Real.exp 1 * Real.exp L *
        Real.exp (-(c_ZFR / (2 * (Module.finrank ℚ K : ℝ) + 1)) * Real.sqrt L)) /
      ((1 + k.natAbs : ℕ) : ℝ) := by
  set Q : ℕ := modulusAnalyticConductor K (GlobalNumberFields.Modulus.one K)
  set d : ℕ := Module.finrank ℚ K; set m : ℕ := 1 + k.natAbs
  set c₁ : ℝ := c_ZFR / (2 * (d : ℝ) + 1)
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr (one_le_modulusAnalyticConductor K _)
  have hd_pos : 0 < d := Module.finrank_pos; have hL_pos : 0 < L := by linarith
  have hL'_pos : 0 < L' := by linarith
  have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hexp4 : (4 : ℝ) ≤ Real.exp (Real.sqrt L) := four_le_exp_sqrt hL10
  have hlog4_le : Real.log 4 ≤ Real.sqrt L :=
    (Real.log_le_log (by norm_num) hexp4).trans_eq (Real.log_exp _)
  have hlogQ_le : Real.log (Q : ℝ) ≤ Real.sqrt L := Real.le_sqrt_of_sq_le hLQ
  have him_le : |ρ.im| ≤ (m : ℝ) := by
    have hb := (mem_criticalHorizontalBand_iff _ _ _).mp hband
    have hadd := abs_add_le (ρ.im - (k : ℝ)) (k : ℝ); rw [sub_add_cancel, abs_int_cast] at hadd
    have hm_cast : (m : ℝ) = 1 + (k.natAbs : ℝ) := by push_cast [m]; rfl
    linarith [hb.2.2]
  have hlog_im3 : Real.log (|ρ.im| + 3) ≤ 2 * Real.sqrt L := by
    have hm3 : |ρ.im| + 3 ≤ 4 * Real.exp (Real.sqrt L) := by
      have h1 : (m : ℝ) ≤ (⌊Real.exp (Real.sqrt L)⌋₊ : ℝ) := Nat.cast_le.mpr hm_le
      linarith [Nat.floor_le (Real.exp_pos (Real.sqrt L)).le, hexp4, him_le]
    exact (Real.log_le_log (by positivity) hm3).trans <| by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; linarith
  have hlog_Qim : Real.log ((Q : ℝ) * (|ρ.im| + 3) ^ d) ≤ (2 * (d : ℝ) + 1) * Real.sqrt L := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left hlog_im3 (Nat.cast_nonneg (α := ℝ) d)]
  have hlog_Qim_pos : 0 < Real.log ((Q : ℝ) * (|ρ.im| + 3) ^ d) := by
    have h3 : (3 : ℝ) ≤ (|ρ.im| + 3) ^ d :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by linarith [abs_nonneg ρ.im]) hd_pos)
    exact Real.log_pos (by nlinarith)
  have hre_le : ρ.re ≤ 1 - c₁ / Real.sqrt L := by
    have hdiv := div_le_div_of_nonneg_left hc_ZFR.le hlog_Qim_pos hlog_Qim
    have hsub : c₁ / Real.sqrt L = c_ZFR / ((2 * (d : ℝ) + 1) * Real.sqrt L) := by
      dsimp only [c₁]; rw [div_div]
    linarith
  have hexp_le : Real.exp (ρ.re * L') ≤ Real.exp 1 * Real.exp L * Real.exp (-c₁ * Real.sqrt L) := by
    have h2 : c₁ * Real.sqrt L ≤ c₁ / Real.sqrt L * L' := by
      calc c₁ * Real.sqrt L = c₁ * (Real.sqrt L * Real.sqrt L) / Real.sqrt L := by
            field_simp [hsqrt_pos.ne']
        _ = c₁ * L / Real.sqrt L := by rw [Real.mul_self_sqrt hL_pos.le]
        _ ≤ c₁ * L' / Real.sqrt L := by gcongr
        _ = c₁ / Real.sqrt L * L' := by ring
    have h1 : ρ.re * L' ≤ (1 - c₁ / Real.sqrt L) * L' :=
      mul_le_mul_of_nonneg_right hre_le hL'_pos.le
    calc Real.exp (ρ.re * L') ≤ Real.exp (L + 1 - c₁ * Real.sqrt L) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * Real.exp L * Real.exp (-c₁ * Real.sqrt L) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, mul_comm (Real.exp L) (Real.exp 1),
            neg_mul]
  exact (norm_bilatLaplace_trapW_band_le_low ha0.le hab hbc hc1 le_rfl (by linarith) k hcs
    hband).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      (Nat.cast_nonneg _))

private lemma sum_φ_low_le {C_LO dK c₁ L L' : ℝ} (hCLO : 0 < C_LO) (hdK : 0 ≤ dK)
    (hc₁ : 0 < c₁) (hL10 : 10 ≤ L) (hLL' : L ≤ L') (hL'2L : L' ≤ 2 * L) :
    ∑ m ∈ Finset.Icc 1 ⌊Real.exp (Real.sqrt L)⌋₊, 4 * C_LO * dK * Real.log ((m : ℝ) + 2) *
        (4 * L' * (Real.exp 1 * Real.exp L * Real.exp (-c₁ * Real.sqrt L)) / (m : ℝ)) ≤
      (128 * C_LO * dK * Real.exp 1 * (40320 / c₁ ^ 8)) * (Real.exp L / L ^ 2) := by
  have hL_pos : 0 < L := by linarith
  have hL'_pos : 0 < L' := by linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
  have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hlog4_le : Real.log 4 ≤ Real.sqrt L :=
    (Real.log_le_log (by norm_num) (four_le_exp_sqrt hL10)).trans_eq (Real.log_exp _)
  set M_zfr : ℕ := ⌊Real.exp (Real.sqrt L)⌋₊
  have hM_ge1 : 1 ≤ M_zfr := Nat.le_floor (by exact_mod_cast (by linarith [four_le_exp_sqrt hL10] :
    (1 : ℝ) ≤ Real.exp _))
  have hM_le : (M_zfr : ℝ) ≤ Real.exp (Real.sqrt L) := Nat.floor_le (Real.exp_pos _).le
  have hsum1 : ∑ m ∈ Finset.Icc 1 M_zfr, 4 * C_LO * dK * Real.log ((m : ℝ) + 2) *
      (4 * L' * (Real.exp 1 * Real.exp L * Real.exp (-c₁ * Real.sqrt L)) / (m : ℝ)) ≤
      64 * C_LO * dK * Real.exp 1 * L * Real.sqrt L * Real.exp L * Real.exp (-c₁ * Real.sqrt L) *
        ∑ m ∈ Finset.Icc 1 M_zfr, (1 : ℝ) / m := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_mem := Finset.mem_Icc.mp hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_mem.1
    have hlogm : Real.log ((m : ℝ) + 2) ≤ 2 * Real.sqrt L := by
      have hm2 : (m : ℝ) + 2 ≤ 4 * Real.exp (Real.sqrt L) := by
        have : (m : ℝ) ≤ (M_zfr : ℝ) := Nat.cast_le.mpr hm_mem.2
        linarith [Real.exp_pos (Real.sqrt L)]
      exact (Real.log_le_log (by positivity) hm2).trans <| by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; linarith
    calc 4 * C_LO * dK * Real.log ((m : ℝ) + 2) *
          (4 * L' * (Real.exp 1 * Real.exp L * Real.exp (-c₁ * Real.sqrt L)) / (m : ℝ))
        ≤ 4 * C_LO * dK * (2 * Real.sqrt L) *
            (4 * (2 * L) * (Real.exp 1 * Real.exp L * Real.exp (-c₁ * Real.sqrt L)) / (m : ℝ)) := by
          gcongr
      _ = 64 * C_LO * dK * Real.exp 1 * L * Real.sqrt L * Real.exp L *
            Real.exp (-c₁ * Real.sqrt L) * ((1 : ℝ) / (m : ℝ)) := by ring
  have hhar : ∑ m ∈ Finset.Icc 1 M_zfr, (1 : ℝ) / m ≤ 2 * Real.sqrt L := by
    have hlog_M : Real.log (M_zfr : ℝ) ≤ Real.sqrt L :=
      (Real.log_le_log (by positivity) hM_le).trans_eq (Real.log_exp _)
    linarith [sum_inv_Icc_le_one_add_log hM_ge1]
  have hpow8 : L ^ 4 * Real.exp (-c₁ * Real.sqrt L) ≤ 40320 / c₁ ^ 8 := by
    have h8 := exp_neg_mul_pow_le hc₁ hsqrt_pos.le 8
    have hsq : Real.sqrt L ^ 8 = L ^ 4 := by
      rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt hL_pos.le]
    rwa [hsq, show (Nat.factorial 8 : ℝ) = 40320 by norm_num] at h8
  calc ∑ m ∈ Finset.Icc 1 M_zfr, 4 * C_LO * dK * Real.log ((m : ℝ) + 2) *
        (4 * L' * (Real.exp 1 * Real.exp L * Real.exp (-c₁ * Real.sqrt L)) / (m : ℝ))
      ≤ 64 * C_LO * dK * Real.exp 1 * L * Real.sqrt L * Real.exp L *
          Real.exp (-c₁ * Real.sqrt L) * (2 * Real.sqrt L) :=
        hsum1.trans (mul_le_mul_of_nonneg_left hhar (by positivity))
    _ = 128 * C_LO * dK * Real.exp 1 * (L ^ 4 * Real.exp (-c₁ * Real.sqrt L)) *
          (Real.exp L / L ^ 2) := by
        have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        calc 64 * C_LO * dK * Real.exp 1 * L * Real.sqrt L * Real.exp L *
              Real.exp (-c₁ * Real.sqrt L) * (2 * Real.sqrt L)
            = 128 * C_LO * dK * Real.exp 1 * Real.exp L * Real.exp (-c₁ * Real.sqrt L) *
                (L * (Real.sqrt L * Real.sqrt L)) := by ring
          _ = 128 * C_LO * dK * Real.exp 1 * Real.exp L * Real.exp (-c₁ * Real.sqrt L) * L ^ 2 := by
              rw [hsq]; ring
          _ = _ := by field_simp [hL_pos.ne']
    _ ≤ (128 * C_LO * dK * Real.exp 1 * (40320 / c₁ ^ 8)) * (Real.exp L / L ^ 2) := by gcongr

private lemma sum_φ_high_le {C_LO dK L : ℝ} (hCLO : 0 < C_LO) (hdK : 0 ≤ dK) (hL10 : 10 ≤ L)
    (M_max : ℕ) :
    ∑ m ∈ Finset.Icc (⌊Real.exp (Real.sqrt L)⌋₊ + 1) M_max,
        4 * C_LO * dK * Real.log ((m : ℝ) + 2) *
          (36 * Real.exp 1 * L ^ 2 * Real.exp L / (m : ℝ) ^ 2) ≤
      (1440 * C_LO * dK * Real.exp 1 * 3628800) * (Real.exp L / L ^ 2) := by
  have hL_pos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  set M_zfr : ℕ := ⌊Real.exp (Real.sqrt L)⌋₊
  have hM_ge1 : 1 ≤ M_zfr := Nat.le_floor (by exact_mod_cast Real.one_le_exp hsqrt_pos.le)
  have hM_le : (M_zfr : ℝ) ≤ Real.exp (Real.sqrt L) := Nat.floor_le (Real.exp_pos _).le
  have hexp_lt_M : Real.exp (Real.sqrt L) < 2 * (M_zfr : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp (Real.sqrt L))
    have h1M : (1 : ℝ) ≤ (M_zfr : ℝ) := Nat.one_le_cast.mpr hM_ge1; linarith
  have hsum2 : ∑ m ∈ Finset.Icc (M_zfr + 1) M_max, 4 * C_LO * dK * Real.log ((m : ℝ) + 2) *
      (36 * Real.exp 1 * L ^ 2 * Real.exp L / (m : ℝ) ^ 2) =
      144 * C_LO * dK * Real.exp 1 * L ^ 2 * Real.exp L *
        ∑ m ∈ Finset.Icc (M_zfr + 1) M_max, Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htail : (Real.log (M_zfr : ℝ) + 4) / (M_zfr : ℝ) ≤
      10 * Real.sqrt L * Real.exp (-Real.sqrt L) := by
    have hsqrt_ge1 : 1 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
    have hlog_M : Real.log (M_zfr : ℝ) ≤ Real.sqrt L :=
      (Real.log_le_log (by positivity) hM_le).trans_eq (Real.log_exp _)
    have hinv : (M_zfr : ℝ)⁻¹ ≤ 2 * Real.exp (-Real.sqrt L) := by
      rw [inv_eq_one_div, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
      nlinarith [hexp_lt_M]
    rw [div_eq_mul_inv]
    calc (Real.log (M_zfr : ℝ) + 4) * (M_zfr : ℝ)⁻¹
        ≤ (5 * Real.sqrt L) * (2 * Real.exp (-Real.sqrt L)) :=
          mul_le_mul (by linarith) hinv (by positivity) (by positivity)
      _ = 10 * Real.sqrt L * Real.exp (-Real.sqrt L) := by ring
  have hpow10 : L ^ 4 * Real.sqrt L * Real.exp (-Real.sqrt L) ≤ 3628800 := by
    have h10 := exp_neg_mul_pow_le one_pos hsqrt_pos.le 10
    have hsq : Real.sqrt L ^ 10 = L ^ 5 := by
      rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, Real.sq_sqrt hL_pos.le]
    rw [one_pow, div_one, neg_one_mul, hsq, show (Nat.factorial 10 : ℝ) = 3628800 by norm_num]
      at h10
    have hle5 : L ^ 4 * Real.sqrt L ≤ L ^ 5 := by
      have : Real.sqrt L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      nlinarith [pow_nonneg hL_pos.le 4]
    exact (mul_le_mul_of_nonneg_right hle5 (Real.exp_nonneg _)).trans h10
  rw [hsum2]
  calc 144 * C_LO * dK * Real.exp 1 * L ^ 2 * Real.exp L *
        ∑ m ∈ Finset.Icc (M_zfr + 1) M_max, Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 2
      ≤ 144 * C_LO * dK * Real.exp 1 * L ^ 2 * Real.exp L *
          ((Real.log (M_zfr : ℝ) + 4) / (M_zfr : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_log_add_two_div_sq_le hM_ge1) (by positivity)
    _ ≤ 144 * C_LO * dK * Real.exp 1 * L ^ 2 * Real.exp L *
          (10 * Real.sqrt L * Real.exp (-Real.sqrt L)) := by gcongr
    _ = 1440 * C_LO * dK * Real.exp 1 * (L ^ 4 * Real.sqrt L * Real.exp (-Real.sqrt L)) *
          (Real.exp L / L ^ 2) := by field_simp [hL_pos.ne']; ring
    _ ≤ (1440 * C_LO * dK * Real.exp 1 * 3628800) * (Real.exp L / L ^ 2) := by gcongr

/-- Unconditional bound on the critical-strip zero sum of `ζ_K(s)` weighted by
`bilatLaplace (Real.trapezoidalContourWeight a b c 1)`. -/
theorem tsum_criticalStrip_zero_trapezoidal_le {K : Type} [Field K] [NumberField K]
    {c_ZFR C_LO : ℝ} (hc_ZFR : 0 < c_ZFR) (hC_LO : 0 < C_LO)
    (hband : ∀ t : ℝ,
      (rayClassBandZeroCount (trivChar K) t 1 : ℝ) ≤ trapezoidalBandBound K C_LO t)
    (exc : Option (GlobalNumberFields.RayClassCharacter (GlobalNumberFields.Modulus.one K) × ℝ))
    (hexc_lt : ∀ χ₁ β₁, exc = some (χ₁, β₁) → β₁ < 1)
    (hzfr : ∀ ρ : ℂ, ρ ∈ criticalStrip → dedekindZetaC K ρ = 0 →
      exc ≠ some (trivChar K, ρ.re) ∨ ρ.im ≠ 0 →
      c_ZFR / Real.log ((modulusAnalyticConductor K (GlobalNumberFields.Modulus.one K) : ℝ) *
        (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re) :
    ∃ C_zero > (0 : ℝ), ∀ {a b c L L' : ℝ}, 0 < a → a < b → b < c → c < 1 →
      2 / (b - a) + 2 / (1 - c) ≤ 9 * L ^ 3 → 10 ≤ L →
      (Real.log (modulusAnalyticConductor K (GlobalNumberFields.Modulus.one K) : ℝ)) ^ 2 ≤ L →
      L ≤ L' → L' ≤ L + 1 →
      Summable (criticalStrip.indicator fun ρ : ℂ ↦
        (analyticOrderNatAt (rayClassHeckeL (trivChar K)) ρ : ℂ) *
          bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-ρ * (L' : ℂ))) →
      L' * ‖∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
        (analyticOrderNatAt (rayClassHeckeL (trivChar K)) ρ : ℂ) *
          bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-ρ * (L' : ℂ))) ρ‖ ≤
        C_zero * (Real.exp L / L ^ 2) := by
  classical
  obtain ⟨C_exc, hC_exc_nn, hexc_sum⟩ := exists_exc_zero_sum_le exc hexc_lt
  set c₁ : ℝ := c_ZFR / (2 * (Module.finrank ℚ K : ℝ) + 1)
  have hc₁_pos : 0 < c₁ := by positivity
  have hLK_nn := dLog_nonneg K
  set C_low : ℝ := 256 * C_LO * dLog K * Real.exp 1 * (40320 / c₁ ^ 8)
  set C_high : ℝ := 2880 * C_LO * dLog K * Real.exp 1 * 3628800
  refine ⟨C_exc + C_low + C_high + 1, by positivity,
    fun {a b c L L'} ha0 hab hbc hc1 hramp hL10 hLQ hLL' hL'1 hsum ↦ ?_⟩
  have hL_pos : 0 < L := by linarith
  have hL'_pos : 0 < L' := by linarith
  have hL'_ge1 : 1 ≤ L' := by linarith
  have hL'_le2L : L' ≤ 2 * L := by linarith
  set M_zfr : ℕ := ⌊Real.exp (Real.sqrt L)⌋₊
  have hM_ge4 : 4 ≤ M_zfr := Nat.le_floor (four_le_exp_sqrt hL10)
  set g : ℂ → ℝ := fun ρ ↦ (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) *
    ‖bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-ρ * (L' : ℂ))‖
  have hnorm_tsum : L' * ‖∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
      (analyticOrderNatAt (rayClassHeckeL (trivChar K)) ρ : ℂ) *
        bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-ρ * (L' : ℂ))) ρ‖ ≤
      ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦ L' * g ρ) ρ := by
    have hnorm : ‖∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
        (analyticOrderNatAt (rayClassHeckeL (trivChar K)) ρ : ℂ) *
          bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-ρ * (L' : ℂ))) ρ‖ ≤
        ∑' ρ : ℂ, criticalStrip.indicator g ρ :=
      (norm_tsum_le_tsum_norm <| hsum.norm.congr fun ρ ↦ by
        by_cases hρ : ρ ∈ criticalStrip
        · simp only [Set.indicator_of_mem hρ, norm_mul, Complex.norm_natCast]
        · simp only [Set.indicator_of_notMem hρ, norm_zero]).trans_eq <|
        tsum_congr fun ρ ↦ by
          by_cases hρ : ρ ∈ criticalStrip
          · rw [rayClassHeckeL_one]
            simp only [g, Set.indicator_of_mem hρ, norm_mul, Complex.norm_natCast]
          · simp only [g, Set.indicator_of_notMem hρ, norm_zero]
    exact (mul_le_mul_of_nonneg_left hnorm hL'_pos.le).trans_eq <| by
      rw [← tsum_mul_left]
      exact tsum_congr fun ρ ↦ by by_cases hρ : ρ ∈ criticalStrip <;> simp [hρ]
  refine hnorm_tsum.trans (Real.tsum_le_of_sum_le
    (fun ρ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) ρ) fun S ↦ ?_)
  set S' := S.filter (fun ρ ↦ ρ ∈ criticalStrip)
  have hS_eq : ∑ ρ ∈ S, criticalStrip.indicator (fun ρ : ℂ ↦ L' * g ρ) ρ = ∑ ρ ∈ S', L' * g ρ := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ρ _ ↦ by
      by_cases hcs : ρ ∈ criticalStrip <;> simp [hcs]
  rw [hS_eq]
  let isExc : ℂ → Prop := fun ρ ↦ exc = some (trivChar K, ρ.re) ∧ ρ.im = 0
  set S_exc := S'.filter isExc; set S_non := S'.filter (fun ρ ↦ ¬ isExc ρ)
  have hsplit_exc : ∑ ρ ∈ S', L' * g ρ = ∑ ρ ∈ S_exc, L' * g ρ + ∑ ρ ∈ S_non, L' * g ρ :=
    (Finset.sum_filter_add_sum_filter_not S' isExc (fun ρ ↦ L' * g ρ)).symm
  have hS_exc_le := hexc_sum S_exc (fun ρ hρ ↦ by
    obtain ⟨hρS', h1, h2⟩ := Finset.mem_filter.mp hρ
    exact ⟨(Finset.mem_filter.mp hρS').2, h1, h2⟩) ha0 hab hbc hc1 (by linarith) hLL' hL'1
  set S_non₀ := S_non.filter (fun ρ ↦ analyticOrderNatAt (dedekindZetaC K) ρ ≠ 0)
  have hS_non_eq : ∑ ρ ∈ S_non, L' * g ρ = ∑ ρ ∈ S_non₀, L' * g ρ :=
    (Finset.sum_filter_of_ne (p := fun ρ ↦ analyticOrderNatAt (dedekindZetaC K) ρ ≠ 0)
      fun ρ _ h h0 ↦ h (by simp [g, h0])).symm
  set K_S := S_non₀.image (fun ρ ↦ ⌊ρ.im⌋)
  let φ : ℕ → ℝ := fun m ↦ 4 * C_LO * dLog K * Real.log ((m : ℝ) + 2) *
    if m ≤ M_zfr then 4 * L' * (Real.exp 1 * Real.exp L * Real.exp (-c₁ * Real.sqrt L)) / (m : ℝ)
    else 36 * Real.exp 1 * L ^ 2 * Real.exp L / (m : ℝ) ^ 2
  have hφ_nn (m : ℕ) : 0 ≤ φ m := by
    dsimp only [φ]; split_ifs <;> refine mul_nonneg (mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]))) (by positivity)
  have hfib : ∑ ρ ∈ S_non₀, L' * g ρ ≤ ∑ k ∈ K_S, φ (1 + k.natAbs) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := K_S) fun ρ hρ ↦ Finset.mem_image_of_mem _ hρ]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    set Bk := S_non₀.filter (fun ρ ↦ ⌊ρ.im⌋ = k); set m : ℕ := 1 + k.natAbs
    have hBk_band : ∀ ρ ∈ Bk, ρ ∈ criticalHorizontalBand (k : ℝ) 1 := fun ρ hρ ↦ by
      obtain ⟨hρ0, hk_eq⟩ := Finset.mem_filter.mp hρ
      have hcs := (mem_criticalStrip_iff _).mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hρ0).1).1).2
      exact (mem_criticalHorizontalBand_iff _ _ _).mpr ⟨hcs.1, hcs.2, hk_eq ▸ abs_le.mpr
        ⟨by linarith [Int.floor_le ρ.im], by linarith [Int.lt_floor_add_one ρ.im]⟩⟩
    have hterm_le : ∀ ρ ∈ Bk, L' * g ρ ≤ (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) *
        (if m ≤ M_zfr then
          4 * L' * (Real.exp 1 * Real.exp L * Real.exp (-c₁ * Real.sqrt L)) / (m : ℝ)
        else 36 * Real.exp 1 * L ^ 2 * Real.exp L / (m : ℝ) ^ 2) := fun ρ hρ ↦ by
      obtain ⟨hρ0, _⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hρ_non, hord0⟩ := Finset.mem_filter.mp hρ0
      obtain ⟨hρS', hnot_exc⟩ := Finset.mem_filter.mp hρ_non
      have hcs_mem := (Finset.mem_filter.mp hρS').2; dsimp only [g]
      rw [mul_left_comm L']; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      split_ifs with hm_le
      · exact low_band_zero_term_le hc_ZFR ha0 hab hbc hc1 hL10 hLQ hLL' hL'1 k hm_le hcs_mem
          (hBk_band ρ hρ) (hzfr ρ hcs_mem (apply_eq_zero_of_analyticOrderNatAt_ne_zero hord0)
            (not_and_or.mp hnot_exc))
      · push Not at hm_le; have hk3 : 3 ≤ k.natAbs := by dsimp [m] at hm_le; omega
        have hexp_le : Real.exp (ρ.re * L') ≤ Real.exp 1 * Real.exp L := by
          calc Real.exp (ρ.re * L') ≤ Real.exp (1 * L') :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
                  ((mem_criticalStrip_iff _).mp hcs_mem).2.le hL'_pos.le)
            _ ≤ Real.exp (L + 1) := Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp 1 * Real.exp L := by rw [Real.exp_add, mul_comm]
        have hband_bd := norm_bilatLaplace_trapW_band_le_high ha0.le hab hbc hc1 le_rfl hL'_ge1
          hk3 hcs_mem (hBk_band ρ hρ)
        calc L' * ‖bilatLaplace (Real.trapezoidalContourWeight a b c 1) (-ρ * (L' : ℂ))‖
            ≤ 4 * (9 * L ^ 3) * (Real.exp 1 * Real.exp L) / (L' * (m : ℝ) ^ 2) :=
              hband_bd.trans (by gcongr)
          _ = 36 * Real.exp 1 * (L ^ 3 / L') * Real.exp L / (m : ℝ) ^ 2 := by ring
          _ ≤ 36 * Real.exp 1 * L ^ 2 * Real.exp L / (m : ℝ) ^ 2 := by
              have hLL'_div : L ^ 3 / L' ≤ L ^ 2 :=
                (div_le_iff₀ hL'_pos).mpr (by nlinarith [sq_nonneg L])
              gcongr
    exact ((Finset.sum_le_sum hterm_le).trans_eq (Finset.sum_mul _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (sum_analyticOrderNatAt_band_le hC_LO hband k Bk hBk_band)
        (by split_ifs <;> positivity))
  set M_max : ℕ := max M_zfr (K_S.sup fun k ↦ 1 + k.natAbs)
  have hfib_m : ∑ k ∈ K_S, φ (1 + k.natAbs) ≤ 2 * ∑ m ∈ Finset.Icc 1 M_max, φ m := by
    rw [← Finset.sum_fiberwise_of_maps_to' (t := Finset.Icc 1 M_max)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, (Finset.le_sup (f := fun k : ℤ ↦
        1 + k.natAbs) hk).trans (le_max_right _ _)⟩) φ, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hcard : (K_S.filter (fun k ↦ 1 + k.natAbs = m)).card ≤ 2 := by
      refine (Finset.card_le_card (t := ({((m - 1 : ℕ) : ℤ), -((m - 1 : ℕ) : ℤ)} :
          Finset ℤ)) fun k hk ↦ ?_).trans Finset.card_le_two
      have hk_eq : k.natAbs = m - 1 := by have := (Finset.mem_filter.mp hk).2; omega
      rcases Int.natAbs_eq k with h | h <;> rw [hk_eq] at h <;> simp [h]
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hφ_nn m)
  have hlow : ∑ m ∈ Finset.Icc 1 M_zfr, φ m ≤ (C_low / 2) * (Real.exp L / L ^ 2) :=
    (Finset.sum_congr rfl fun m hm ↦ by dsimp only [φ]; rw [ite_eq_left
      (Finset.mem_Icc.mp hm).2]).trans_le <|
      (sum_φ_low_le hC_LO hLK_nn hc₁_pos hL10 hLL' hL'_le2L).trans_eq (by dsimp only [C_low]; ring)
  have hhigh : ∑ m ∈ Finset.Icc (M_zfr + 1) M_max, φ m ≤ (C_high / 2) * (Real.exp L / L ^ 2) :=
    (Finset.sum_congr rfl fun m hm ↦ by
      have hgt : ¬ m ≤ M_zfr := by have := (Finset.mem_Icc.mp hm).1; omega
      dsimp only [φ]; rw [ite_eq_right (fun h ↦ absurd h hgt)]).trans_le <|
      (sum_φ_high_le hC_LO hLK_nn hL10 M_max).trans_eq (by dsimp only [C_high]; ring)
  have hS_non_le : ∑ ρ ∈ S_non, L' * g ρ ≤ (C_low + C_high) * (Real.exp L / L ^ 2) := by
    rw [hS_non_eq]; refine (hfib.trans hfib_m).trans ?_
    rw [show Finset.Icc 1 M_max = Finset.Icc 1 M_zfr ∪ Finset.Icc (M_zfr + 1) M_max by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
    linarith
  linarith [hsplit_exc, hS_exc_le, hS_non_le, show (0 : ℝ) ≤ Real.exp L / L ^ 2 by positivity]

end BandAndZeroBounds

end NumberField
