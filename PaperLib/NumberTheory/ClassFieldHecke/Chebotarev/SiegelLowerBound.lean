/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.ZeroRepulsion

/-!
# Effective lower bound for a real Siegel zero of a Dedekind zeta function

This module proves the unconditional effective lower bound `one_sub_siegelZero_ge`: for every
number field `K` and any real zero `β₁` of `entireHeckeL 1`,
`Real.exp (-60000025 * logConductorHeight 1 0) ≤ 1 - β₁`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain Metric NumberField NumberField.InfinitePlace Set Topology
open scoped ComplexConjugate nonZeroDivisors NumberField

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Effective lower bound for a real Siegel zero of `ζ_K` -/

/-- Elementary Stirling lower bound: `n! * exp n ≤ (n + 1)^(n + 1)` for all `n : ℕ`. -/
private theorem factorial_mul_exp_le (n : ℕ) :
    (n.factorial : ℝ) * Real.exp (n : ℝ) ≤ ((n : ℝ) + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hexp_step : Real.exp (1 : ℝ) ≤ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) := by
      have h1 : 1 - 1 / ((n : ℝ) + 2) ≤ Real.exp (-(1 / ((n : ℝ) + 2))) := by
        linarith [Real.add_one_le_exp (-(1 / ((n : ℝ) + 2)))]
      have h2 : ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 - 1 / ((n : ℝ) + 2) := by
        field_simp [hpos2.ne']; ring
      rw [← h2, Real.exp_neg] at h1
      have hinv : Real.exp (1 / ((n : ℝ) + 2)) ≤ ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
        have h3 := inv_anti₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / ((n : ℝ) + 2)) h1
        rwa [inv_inv, inv_div] at h3
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hinv (n + 2)
      rw [← Real.exp_nat_mul] at hpow
      have hmul : ((n + 2 : ℕ) : ℝ) * (1 / ((n : ℝ) + 2)) = 1 := by
        push_cast; field_simp [hpos2.ne']
      rwa [hmul] at hpow
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.exp_add]
    calc (((n : ℝ) + 1) * (n.factorial : ℝ)) * (Real.exp (n : ℝ) * Real.exp 1)
        = ((n : ℝ) + 1) * ((n.factorial : ℝ) * Real.exp (n : ℝ)) * Real.exp 1 := by ring
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (n + 1) *
            (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) := by
          gcongr
      _ = ((n : ℝ) + 1) ^ (n + 2) * (((n : ℝ) + 2) ^ (n + 2) / ((n : ℝ) + 1) ^ (n + 2)) := by
          rw [div_pow, ← pow_succ']
      _ = ((n : ℝ) + 2) ^ (n + 2) := by
          field_simp [pow_ne_zero (n + 2) hpos1.ne']
      _ = ((n : ℝ) + 1 + 1) ^ (n + 1 + 1) := by ring

/-- Every number field has a height-one prime ideal `P` lying over `2`, hence with
`2 ≤ N(P) ≤ 2^[K : ℚ]`. -/
private theorem exists_prime_absNorm_le_two_pow :
    ∃ P : HeightOneSpectrum (𝓞 K),
      2 ≤ Ideal.absNorm P.asIdeal ∧ Ideal.absNorm P.asIdeal ≤ 2 ^ Module.finrank ℚ K := by
  let I : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K)}
  have hI_norm : Ideal.absNorm I = 2 ^ Module.finrank ℚ K := by
    have h := Ideal.absNorm_span_natCast (S := 𝓞 K) 2
    simpa [I, NumberField.RingOfIntegers.rank K] using h
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hI_norm
    exact absurd hI_norm.symm (pow_ne_zero _ (by norm_num))
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    rw [htop, Ideal.absNorm_top] at hI_norm
    have h2 : 2 ≤ 2 ^ Module.finrank ℚ K := by
      have : 2 ^ 1 ≤ 2 ^ Module.finrank ℚ K :=
        Nat.pow_le_pow_right (by norm_num) (Module.finrank_pos (R := ℚ) (M := K))
      simpa using this
    omega
  obtain ⟨M, hM_max, hIM⟩ := Ideal.exists_le_maximal I hI_ne_top
  have hM_ne_bot : M ≠ ⊥ := ne_bot_of_le_ne_bot hI_ne_bot hIM
  let P : HeightOneSpectrum (𝓞 K) := ⟨M, hM_max.isPrime, hM_ne_bot⟩
  refine ⟨P, ?_, ?_⟩
  · have h2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := two_le_absNorm_asIdeal_real P
    exact_mod_cast h2
  · have hdvd : Ideal.absNorm P.asIdeal ∣ Ideal.absNorm I :=
      Ideal.absNorm_dvd_absNorm_of_le hIM
    rw [hI_norm] at hdvd
    exact Nat.le_of_dvd (pow_pos (by norm_num) _) hdvd

/-- Helper: higher derivative of `w ↦ f (w / 2)` on `Re w > 0`. -/
private theorem iteratedDeriv_comp_half (f : ℂ → ℂ) (k : ℕ) (z : ℂ)
    (hf : DifferentiableOn ℂ f {w : ℂ | 0 < w.re}) (hz : 0 < z.re) :
    iteratedDeriv k (fun w : ℂ ↦ f (w / 2)) z = (2 : ℂ)⁻¹ ^ k * iteratedDeriv k f (z / 2) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : iteratedDeriv k (fun w : ℂ ↦ f (w / 2)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (2 : ℂ)⁻¹ ^ k * iteratedDeriv k f (w / 2) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact ih w hw
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hz2 : 0 < (z / 2).re := by simp [hz]
    have hdiff_k : DifferentiableAt ℂ (iteratedDeriv k f) (z / 2) := by
      have hcd := (hf.analyticOnNhd hopen).contDiffOn (n := (k + 1 : ℕ)) hopen.uniqueDiffOn
      have h1 := (hcd.differentiableOn_iteratedDerivWithin (m := k)
        (Nat.cast_lt.mpr k.lt_succ_self) hopen.uniqueDiffOn (z / 2) hz2).differentiableAt
        (hopen.mem_nhds hz2)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz2] with w hw
      exact (iteratedDerivWithin_of_isOpen hopen hw).symm
    have hcomp : HasDerivAt (fun w : ℂ ↦ iteratedDeriv k f (w / 2))
        (deriv (iteratedDeriv k f) (z / 2) * (2 : ℂ)⁻¹) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ w / 2) (2 : ℂ)⁻¹ z := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const (2 : ℂ)⁻¹
      exact hdiff_k.hasDerivAt.comp z h1
    rw [(hcomp.const_mul ((2 : ℂ)⁻¹ ^ k)).deriv, iteratedDeriv_succ, pow_succ]
    ring

/-- At `u = 0` (`s = 1 + r` real), the archimedean + `s = 0` term in `higherVonMangoldtSum` has
nonpositive real part: `(higherGammaZeroError K m r 0).re ≤ 0` for all `2 ≤ m` and `0 < r`. -/
private theorem re_higherGammaZeroError_zero_nonpos {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 < r) :
    (higherGammaZeroError K m r 0).re ≤ 0 := by
  set k : ℕ := m - 1
  have hk1 : 1 ≤ k := by omega
  have hkm : k + 1 = m := by omega
  set s : ℂ := ((1 + r : ℝ) : ℂ)
  have hs_eq : ((1 + r : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = s := by simp [s]
  have hs_re : s.re = 1 + r := by simp [s]
  set U : Set ℂ := {w : ℂ | 1 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ U := by change 1 < s.re; linarith
  have hU_nat : ∀ w ∈ U, ∀ n : ℕ, w ≠ -(n : ℂ) := fun w hw n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [show 1 < w.re from hw, Nat.cast_nonneg (α := ℝ) n]
  have hdig_diff : DifferentiableOn ℂ Complex.digamma {w : ℂ | 0 < w.re} := fun w hw ↦ by
    have hne : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h ↦ by
      have := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at this
      linarith [show 0 < w.re from hw, Nat.cast_nonneg (α := ℝ) n]
    have hev : Complex.digamma =ᶠ[𝓝 w] fun z : ℂ ↦
        logDeriv Gammaℂ z + (Real.log (2 * Real.pi) : ℂ) := by
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds hw] with z hz
      have hzn : ∀ n : ℕ, z ≠ -(n : ℂ) := fun n h ↦ by
        have := congrArg Complex.re h
        simp only [Complex.neg_re, Complex.natCast_re] at this
        linarith [show 0 < z.re from hz, Nat.cast_nonneg (α := ℝ) n]
      rw [Complex.logDeriv_Gammaℂ hzn]; ring
    have han := (Complex.analyticAt_logDeriv_Gammaℂ
      (Complex.Gammaℂ_ne_zero_of_re_pos hw)).differentiableAt.add
      (differentiableAt_const (c := (Real.log (2 * Real.pi) : ℂ)))
    exact (han.congr_of_eventuallyEq hev).differentiableWithinAt
  have hinf_empty : (1 : PrimitiveRayClassCharacter K).conductor.infinitePart = ∅ := by
    rw [PrimitiveRayClassCharacter.conductor_one,
      TauCeti.GlobalNumberFields.Modulus.one_infinitePart]
  have hev_Γ : logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K)) =ᶠ[𝓝 s]
      fun w : ℂ ↦ (nrRealPlaces K : ℂ) * logDeriv Gammaℝ w +
        (nrComplexPlaces K : ℂ) * logDeriv Gammaℂ w := by
    filter_upwards [hU.mem_nhds hsU] with w hw
    rw [logDeriv_heckeGammaFactor _ (hU_nat w hw), hinf_empty]
    simp
  have hcd_R : ContDiffAt ℂ k (fun w : ℂ ↦ (nrRealPlaces K : ℂ) * logDeriv Gammaℝ w) s :=
    (analyticAt_const.mul (Complex.analyticAt_logDeriv_Gammaℝ
      (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)))).contDiffAt.of_le le_top
  have hcd_C : ContDiffAt ℂ k (fun w : ℂ ↦ (nrComplexPlaces K : ℂ) * logDeriv Gammaℂ w) s :=
    (analyticAt_const.mul (Complex.analyticAt_logDeriv_Gammaℂ
      (Complex.Gammaℂ_ne_zero_of_re_pos (by linarith)))).contDiffAt.of_le le_top
  have hR_val : iteratedDeriv k (logDeriv Gammaℝ) s =
      (-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ) *
        ∑' n : ℕ, (((1 + r + 2 * (n : ℝ) : ℝ) : ℂ) ^ m)⁻¹ := by
    have hev : logDeriv Gammaℝ =ᶠ[𝓝 s] fun w : ℂ ↦
        -(Real.log Real.pi : ℂ) / 2 + (2 : ℂ)⁻¹ * Complex.digamma (w / 2) := by
      filter_upwards [hU.mem_nhds hsU] with w hw
      rw [Complex.logDeriv_Gammaℝ fun n h ↦ hU_nat w hw (2 * n) (by push_cast; exact h)]
      ring
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_add hk1, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_half _ k s hdig_diff (by linarith),
      iteratedDeriv_digamma_eq_tsum hk1 (by simp [hs_re]; linarith)]
    have h2m : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ k = (2 : ℂ)⁻¹ ^ m := by rw [← pow_succ', hkm]
    rw [← mul_assoc, ← mul_assoc, h2m,
      show (2 : ℂ)⁻¹ ^ m * ((-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ)) *
        ∑' n : ℕ, ((s / 2 + (n : ℂ)) ^ (k + 1))⁻¹ =
        (-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ) *
          ((2 : ℂ)⁻¹ ^ m * ∑' n : ℕ, ((s / 2 + (n : ℂ)) ^ m)⁻¹) by rw [hkm]; ring,
      ← tsum_mul_left]
    congr 1; refine tsum_congr fun n ↦ ?_
    rw [← inv_pow, ← inv_pow, ← mul_pow]; congr 1; rw [← mul_inv]; congr 1
    dsimp only [s]; push_cast; ring
  have hC_val : iteratedDeriv k (logDeriv Gammaℂ) s =
      (-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ) *
        ∑' n : ℕ, (((1 + r + (n : ℝ) : ℝ) : ℂ) ^ m)⁻¹ := by
    have hev : logDeriv Gammaℂ =ᶠ[𝓝 s] fun w : ℂ ↦
        -(Real.log (2 * Real.pi) : ℂ) + Complex.digamma w := by
      filter_upwards [hU.mem_nhds hsU] with w hw
      rw [Complex.logDeriv_Gammaℂ (hU_nat w hw)]; ring
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_add hk1,
      iteratedDeriv_digamma_eq_tsum hk1 (by linarith), hkm]
    congr 1; refine tsum_congr fun n ↦ ?_
    dsimp only [s]; push_cast; rfl
  have hiter_Γ : iteratedDeriv k
      (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter K))) s =
      (-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ) *
        ((nrRealPlaces K : ℂ) * ∑' n : ℕ, (((1 + r + 2 * (n : ℝ) : ℝ) : ℂ) ^ m)⁻¹ +
          (nrComplexPlaces K : ℂ) * ∑' n : ℕ, (((1 + r + (n : ℝ) : ℝ) : ℂ) ^ m)⁻¹) := by
    rw [hev_Γ.iteratedDeriv_eq k, iteratedDeriv_fun_add hcd_R hcd_C,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hR_val, hC_val]
    ring
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  have hfact_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsum_R : Summable (fun n : ℕ ↦ ((1 + r + 2 * (n : ℝ)) ^ m)⁻¹) := by
    have h1 := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    rw [← summable_nat_add_iff 1] at h1
    refine h1.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [one_div]; refine inv_anti₀ (by positivity) ?_
    have hge : (n : ℝ) + 1 ≤ 1 + r + 2 * (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc ((n + 1 : ℕ) : ℝ) ^ 2 = ((n : ℝ) + 1) ^ 2 := by push_cast; rfl
      _ ≤ ((n : ℝ) + 1) ^ m := pow_le_pow_right₀ h1n hm
      _ ≤ (1 + r + 2 * (n : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) hge m
  have hsum_C : Summable (fun n : ℕ ↦ ((1 + r + (n : ℝ)) ^ m)⁻¹) := by
    have h1 := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    rw [← summable_nat_add_iff 1] at h1
    refine h1.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [one_div]; refine inv_anti₀ (by positivity) ?_
    have hge : (n : ℝ) + 1 ≤ 1 + r + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc ((n + 1 : ℕ) : ℝ) ^ 2 = ((n : ℝ) + 1) ^ 2 := by push_cast; rfl
      _ ≤ ((n : ℝ) + 1) ^ m := pow_le_pow_right₀ h1n hm
      _ ≤ (1 + r + (n : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) hge m
  have htsum_R_ofReal : (∑' n : ℕ, (((1 + r + 2 * (n : ℝ) : ℝ) : ℂ) ^ m)⁻¹) =
      ((∑' n : ℕ, ((1 + r + 2 * (n : ℝ)) ^ m)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ by push_cast; rfl
  have htsum_C_ofReal : (∑' n : ℕ, (((1 + r + (n : ℝ) : ℝ) : ℂ) ^ m)⁻¹) =
      ((∑' n : ℕ, ((1 + r + (n : ℝ)) ^ m)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ by push_cast; rfl
  have herr_eq : (higherGammaZeroError K m r 0).re =
      (r / (1 + r)) ^ m -
        r ^ m * ((nrRealPlaces K : ℝ) * ∑' n : ℕ, ((1 + r + 2 * (n : ℝ)) ^ m)⁻¹ +
          (nrComplexPlaces K : ℝ) * ∑' n : ℕ, ((1 + r + (n : ℝ)) ^ m)⁻¹) := by
    rw [higherGammaZeroError_def]
    rw [hs_eq, show m - 1 = k from rfl, hiter_Γ, htsum_R_ofReal, htsum_C_ofReal]
    have hcoeff : ((r : ℂ) ^ m / (k.factorial : ℂ)) * (-1 : ℂ) ^ k *
        ((-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ)) = -((r : ℂ) ^ m) := by
      calc ((r : ℂ) ^ m / (k.factorial : ℂ)) * (-1 : ℂ) ^ k *
            ((-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ))
          = ((r : ℂ) ^ m / (k.factorial : ℂ)) * (k.factorial : ℂ) *
              ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (k + 1)) := by ring
        _ = -((r : ℂ) ^ m) := by rw [hsign, div_mul_cancel₀ _ hfact_ne]; ring
    rw [← mul_assoc _ ((-1 : ℂ) ^ (k + 1) * (k.factorial : ℂ)), hcoeff]
    have hrhs : ((r : ℂ) / s) ^ m + -((r : ℂ) ^ m) *
        ((nrRealPlaces K : ℂ) * ((∑' n : ℕ, ((1 + r + 2 * (n : ℝ)) ^ m)⁻¹ : ℝ) : ℂ) +
          (nrComplexPlaces K : ℂ) * ((∑' n : ℕ, ((1 + r + (n : ℝ)) ^ m)⁻¹ : ℝ) : ℂ)) =
        (((r / (1 + r)) ^ m -
          r ^ m * ((nrRealPlaces K : ℝ) * ∑' n : ℕ, ((1 + r + 2 * (n : ℝ)) ^ m)⁻¹ +
            (nrComplexPlaces K : ℝ) * ∑' n : ℕ, ((1 + r + (n : ℝ)) ^ m)⁻¹) : ℝ) : ℂ) := by
      dsimp only [s]; push_cast; ring
    rw [hrhs, Complex.ofReal_re]
  rw [herr_eq]
  have hR0 : ((1 + r) ^ m)⁻¹ ≤ ∑' n : ℕ, ((1 + r + 2 * (n : ℝ)) ^ m)⁻¹ := by
    have h := hsum_R.le_tsum 0 (fun _ _ ↦ by positivity)
    simpa using h
  have hC0 : ((1 + r) ^ m)⁻¹ ≤ ∑' n : ℕ, ((1 + r + (n : ℝ)) ^ m)⁻¹ := by
    have h := hsum_C.le_tsum 0 (fun _ _ ↦ by positivity)
    simpa using h
  have hplaces : (1 : ℝ) ≤ (nrRealPlaces K : ℝ) + (nrComplexPlaces K : ℝ) := by
    have hdeg := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    have hpos := Module.finrank_pos (R := ℚ) (M := K)
    exact_mod_cast (by omega : 1 ≤ nrRealPlaces K + nrComplexPlaces K)
  have hge : (r / (1 + r)) ^ m ≤
      r ^ m * ((nrRealPlaces K : ℝ) * ∑' n : ℕ, ((1 + r + 2 * (n : ℝ)) ^ m)⁻¹ +
        (nrComplexPlaces K : ℝ) * ∑' n : ℕ, ((1 + r + (n : ℝ)) ^ m)⁻¹) := by
    calc (r / (1 + r)) ^ m = r ^ m * (1 * ((1 + r) ^ m)⁻¹) := by rw [div_pow, div_eq_mul_inv]; ring
      _ ≤ r ^ m * (((nrRealPlaces K : ℝ) + (nrComplexPlaces K : ℝ)) * ((1 + r) ^ m)⁻¹) := by
          gcongr
      _ = r ^ m * ((nrRealPlaces K : ℝ) * ((1 + r) ^ m)⁻¹ +
            (nrComplexPlaces K : ℝ) * ((1 + r) ^ m)⁻¹) := by ring
      _ ≤ r ^ m * ((nrRealPlaces K : ℝ) * ∑' n : ℕ, ((1 + r + 2 * (n : ℝ)) ^ m)⁻¹ +
            (nrComplexPlaces K : ℝ) * ∑' n : ℕ, ((1 + r + (n : ℝ)) ^ m)⁻¹) := by gcongr
  linarith

/-- Single-prime lower bound for `(higherVonMangoldtSum K m r 0).re`: choosing the prime power
`q^j` of a prime ideal over `2` closest above `exp (m / (1 + r))` gives
`(1 / (6 * m)) * (r / (1 + r))^m * exp (-2 * L₀) ≤ (higherVonMangoldtSum K m r 0).re`
for `2 ≤ m` and `0 < r ≤ 1`. -/
private theorem re_higherVonMangoldtSum_zero_ge {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) :
    (1 / (6 * (m : ℝ))) * (r / (1 + r)) ^ m *
        Real.exp (-2 * logConductorHeight (1 : PrimitiveRayClassCharacter K) 0) ≤
      (higherVonMangoldtSum K m r 0).re := by
  set a : ℕ → ℂ := fun n ↦ (primeVonMangoldtCoeff K Set.univ n : ℂ)
  have habs_le : LSeries.abscissaOfAbsConv a ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
    exact (LSeriesHasSum_primeVonMangoldtCoeff_univ (K := K) (s := (y : ℂ))
      (by simpa using hy)).LSeriesSummable
  set s0 : ℂ := ((1 + r : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I
  have hs0_re : 1 < s0.re := by simp [s0]; linarith
  have hev : (fun z : ℂ ↦ -logDeriv (heckeL (1 : PrimitiveRayClassCharacter K)) z) =ᶠ[𝓝 s0]
      LSeries a := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs0_re] with z hz
    exact (LSeriesHasSum.LSeries_eq (hasSum_neg_logDeriv_heckeL_one (K := K) hz)).symm
  have hlt : LSeries.abscissaOfAbsConv a < (s0.re : EReal) :=
    lt_of_le_of_lt habs_le (by exact_mod_cast hs0_re)
  set fac : ℝ := r ^ m / ((m - 1).factorial : ℝ)
  have hfac_nn : 0 ≤ fac := by positivity
  have hS_eq : higherVonMangoldtSum K m r 0 =
      (fac : ℂ) * LSeries (LSeries.logMul^[m - 1] a) s0 := by
    rw [higherVonMangoldtSum_def, show ((1 + r : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = s0 from rfl,
      hev.iteratedDeriv_eq (m - 1), LSeries_iteratedDeriv (m - 1) hlt]
    have hsign : (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m - 1) = 1 := by rw [← mul_pow]; norm_num
    calc ((r : ℂ) ^ m / ((m - 1).factorial : ℂ)) * (-1 : ℂ) ^ (m - 1) *
          ((-1 : ℂ) ^ (m - 1) * LSeries (LSeries.logMul^[m - 1] a) s0)
        = ((r : ℂ) ^ m / ((m - 1).factorial : ℂ)) *
            ((-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m - 1)) *
            LSeries (LSeries.logMul^[m - 1] a) s0 := by ring
      _ = (fac : ℂ) * LSeries (LSeries.logMul^[m - 1] a) s0 := by
          rw [hsign, mul_one]; dsimp only [fac]; push_cast; rfl
  have hsum0 : LSeriesSummable (LSeries.logMul^[m - 1] a) s0 := by
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    rw [LSeries.abscissaOfAbsConv_logPowMul]
    exact lt_of_le_of_lt habs_le (by exact_mod_cast hs0_re)
  have hHas0 := Complex.reCLM.hasSum (hsum0.hasSum.mul_left (fac : ℂ))
  simp only [Complex.reCLM_apply] at hHas0
  have hlogMul : ∀ k n : ℕ, LSeries.logMul^[k] a n =
      ((primeVonMangoldtCoeff K Set.univ n * (Real.log n) ^ k : ℝ) : ℂ) := by
    intro k n
    induction k with
    | zero => simp [a]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change Complex.log (n : ℂ) * LSeries.logMul^[k] a n = _
      rw [ih, ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      push_cast; ring
  have hterm_re : ∀ n : ℕ,
      ((fac : ℂ) * LSeries.term (LSeries.logMul^[m - 1] a) s0 n).re =
        if n = 0 then 0 else
          fac * (primeVonMangoldtCoeff K Set.univ n * (Real.log n) ^ (m - 1)) *
            (n : ℝ) ^ (-(1 + r)) := fun n ↦ by
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, hlogMul, div_eq_mul_inv]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hpow : ((n : ℂ) ^ s0)⁻¹ = (((n : ℝ) ^ (-(1 + r)) : ℝ) : ℂ) := by
        rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
          Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp]
        congr 1; dsimp only [s0]; push_cast; ring
      rw [hpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
  have hre_eq : (higherVonMangoldtSum K m r 0).re =
      ∑' n : ℕ, ((fac : ℂ) * LSeries.term (LSeries.logMul^[m - 1] a) s0 n).re := by
    rw [hS_eq, LSeries]; exact hHas0.tsum_eq.symm
  -- Pick a prime ideal `P` over `2`, and `j = ⌈m / ((1 + r) * log N(P))⌉`.
  obtain ⟨P, hP2, hPle⟩ := exists_prime_absNorm_le_two_pow (K := K)
  set q : ℕ := Ideal.absNorm P.asIdeal
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hP2
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hlogq_ge : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hq2
  have hlogq_le : Real.log (q : ℝ) ≤ logConductorHeight (1 : PrimitiveRayClassCharacter K) 0 := by
    have hq_r : (q : ℝ) ≤ (2 : ℝ) ^ Module.finrank ℚ K := by exact_mod_cast hPle
    have h1 : Real.log (q : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Real.log 2 := by
      calc Real.log (q : ℝ) ≤ Real.log ((2 : ℝ) ^ Module.finrank ℚ K) :=
            Real.log_le_log (by linarith) hq_r
        _ = (Module.finrank ℚ K : ℝ) * Real.log 2 := by rw [Real.log_pow]
    have hD : 0 ≤ Real.log (analyticConductor (1 : PrimitiveRayClassCharacter K)) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos _))
    have h24 : Real.log 2 ≤ Real.log (|(0 : ℝ)| + 4) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [logConductorHeight_def]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)]
  set j : ℕ := Nat.ceil ((m : ℝ) / ((1 + r) * Real.log (q : ℝ)))
  have hj_pos : 0 < j := Nat.ceil_pos.mpr (by positivity)
  set N : ℕ := q ^ j
  have hN_ne : N ≠ 0 := pow_ne_zero j (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN_ne)
  -- Show `primeVonMangoldtCoeff K Set.univ N ≥ log q`.
  have hΛ_ge : Real.log (q : ℝ) ≤ primeVonMangoldtCoeff K Set.univ N := by
    rw [primeVonMangoldtCoeff_apply]
    let A : (Ideal (𝓞 K))⁰ :=
      ⟨P.asIdeal ^ j, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero j P.ne_bot)⟩
    have hA_mem : A ∈ normFiber K N := by
      rw [mem_normFiber]; dsimp only [A, N, q]; rw [map_pow]
    have hA_wt : primeVonMangoldtWeight K Set.univ A = Real.log (q : ℝ) :=
      primeVonMangoldtWeight_of_pow_of_mem (Set.mem_univ P) hj_pos rfl
    rw [← hA_wt]
    exact Finset.single_le_sum (fun I _ ↦ primeVonMangoldtWeight_nonneg _ I) hA_mem
  -- Single term `N` is bounded above by the full nonnegative sum.
  have hsingle_le : ((fac : ℂ) * LSeries.term (LSeries.logMul^[m - 1] a) s0 N).re ≤
      (higherVonMangoldtSum K m r 0).re := by
    rw [hre_eq]
    refine hHas0.summable.le_tsum N fun n _ ↦ ?_
    rw [hterm_re n]
    split_ifs
    · exact le_rfl
    · have := primeVonMangoldtCoeff_nonneg (K := K) Set.univ n
      have := Real.log_natCast_nonneg n
      positivity
  rw [hterm_re N, ite_eq_right_iff.mpr (fun h ↦ absurd h hN_ne)] at hsingle_le
  -- Bound the `N`-th term from below using `m ≤ y ≤ m + 2 L₀` where `y = (1 + r) * log N`.
  set y : ℝ := (1 + r) * Real.log (N : ℝ)
  have hlogN_eq : Real.log (N : ℝ) = (j : ℝ) * Real.log (q : ℝ) := by
    dsimp only [N]; rw [Nat.cast_pow, Real.log_pow]
  have hy_ge : (m : ℝ) ≤ y := by
    have hj_ge : (m : ℝ) / ((1 + r) * Real.log (q : ℝ)) ≤ (j : ℝ) := Nat.le_ceil _
    have h1 : (m : ℝ) ≤ (j : ℝ) * ((1 + r) * Real.log (q : ℝ)) :=
      (div_le_iff₀ (by positivity)).mp hj_ge
    dsimp only [y]; rw [hlogN_eq]; linarith
  have hy_le : y ≤ (m : ℝ) + 2 * logConductorHeight (1 : PrimitiveRayClassCharacter K) 0 := by
    have hj_lt : (j : ℝ) < (m : ℝ) / ((1 + r) * Real.log (q : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (j : ℝ) * ((1 + r) * Real.log (q : ℝ)) ≤
        (m : ℝ) + (1 + r) * Real.log (q : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hj_lt.le (show (0 : ℝ) ≤ (1 + r) * Real.log (q : ℝ) by
        positivity)
      have hsimp : ((m : ℝ) / ((1 + r) * Real.log (q : ℝ)) + 1) * ((1 + r) * Real.log (q : ℝ)) =
          (m : ℝ) + (1 + r) * Real.log (q : ℝ) := by
        field_simp [show (1 + r) * Real.log (q : ℝ) ≠ 0 by positivity]
      linarith
    have h2 : (1 + r) * Real.log (q : ℝ) ≤
        2 * logConductorHeight (1 : PrimitiveRayClassCharacter K) 0 := by
      nlinarith
    dsimp only [y]; rw [hlogN_eq]; linarith
  have hstirling : (1 : ℝ) / (m : ℝ) ≤
      (m : ℝ) ^ (m - 1) * Real.exp (-((m - 1 : ℕ) : ℝ)) / ((m - 1).factorial : ℝ) := by
    have hs := factorial_mul_exp_le (m - 1)
    have hm1 : (m - 1 : ℕ) + 1 = m := Nat.sub_add_cancel (by omega)
    have hm1_r : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
    rw [hm1, hm1_r] at hs
    rw [Real.exp_neg, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (Real.exp ((m - 1 : ℕ) : ℝ) * ((m - 1).factorial : ℝ))
        = ((m - 1).factorial : ℝ) * Real.exp ((m - 1 : ℕ) : ℝ) := by ring
      _ ≤ (m : ℝ) ^ m := hs
      _ = (m : ℝ) ^ (m - 1) * (m : ℝ) := by rw [← pow_succ, hm1]
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hexp1_le : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hN_rpow : (N : ℝ) ^ (-(1 + r)) = Real.exp (-y) := by
    rw [Real.rpow_def_of_pos hN_pos]; congr 1; dsimp only [y]; ring
  have hlogN_pow : (Real.log (N : ℝ)) ^ (m - 1) = y ^ (m - 1) / (1 + r) ^ (m - 1) := by
    have : Real.log (N : ℝ) = y / (1 + r) := by
      dsimp only [y]; field_simp [show (1 + r : ℝ) ≠ 0 by linarith]
    rw [this, div_pow]
  have hexp_y : Real.exp (-1) * Real.exp (-((m - 1 : ℕ) : ℝ)) *
      Real.exp (-2 * logConductorHeight (1 : PrimitiveRayClassCharacter K) 0) ≤ Real.exp (-y) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hm1_r : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
    linarith
  have hpow_y : (m : ℝ) ^ (m - 1) ≤ y ^ (m - 1) :=
    pow_le_pow_left₀ (by positivity) hy_ge (m - 1)
  have hprod_ge :
      (1 / (6 * (m : ℝ))) * (r / (1 + r)) ^ m *
        Real.exp (-2 * logConductorHeight (1 : PrimitiveRayClassCharacter K) 0) ≤
      fac * (primeVonMangoldtCoeff K Set.univ N * (Real.log (N : ℝ)) ^ (m - 1)) *
        (N : ℝ) ^ (-(1 + r)) := by
    rw [hN_rpow, hlogN_pow]
    have hrearr : fac * (Real.log (q : ℝ) * (y ^ (m - 1) / (1 + r) ^ (m - 1))) * Real.exp (-y) =
        (Real.log (q : ℝ) * (1 + r)) * (r / (1 + r)) ^ m *
          (y ^ (m - 1) * Real.exp (-y) / ((m - 1).factorial : ℝ)) := by
      dsimp only [fac]
      have hm1 : (1 + r) ^ m = (1 + r) ^ (m - 1) * (1 + r) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [div_pow, hm1]
      field_simp [show (1 + r : ℝ) ≠ 0 by linarith,
        show ((m - 1).factorial : ℝ) ≠ 0 by positivity]
    have hcoeff_ge : (1 / 6 : ℝ) ≤ (Real.log (q : ℝ) * (1 + r)) * Real.exp (-1) := by
      rw [Real.exp_neg]
      have hinv3 : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
        have := inv_anti₀ (Real.exp_pos 1) hexp1_le; linarith
      have hlog_prod : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) * (1 + r) := by nlinarith
      nlinarith
    calc (1 / (6 * (m : ℝ))) * (r / (1 + r)) ^ m *
          Real.exp (-2 * logConductorHeight (1 : PrimitiveRayClassCharacter K) 0)
        = (1 / 6 : ℝ) * (r / (1 + r)) ^ m *
            ((1 / (m : ℝ)) *
              Real.exp (-2 * logConductorHeight (1 : PrimitiveRayClassCharacter K) 0)) := by
          ring
      _ ≤ ((Real.log (q : ℝ) * (1 + r)) * Real.exp (-1)) * (r / (1 + r)) ^ m *
            (((m : ℝ) ^ (m - 1) * Real.exp (-((m - 1 : ℕ) : ℝ)) / ((m - 1).factorial : ℝ)) *
              Real.exp (-2 * logConductorHeight (1 : PrimitiveRayClassCharacter K) 0)) := by
          gcongr
      _ = (Real.log (q : ℝ) * (1 + r)) * (r / (1 + r)) ^ m *
            ((m : ℝ) ^ (m - 1) *
              (Real.exp (-1) * Real.exp (-((m - 1 : ℕ) : ℝ)) *
                Real.exp (-2 * logConductorHeight (1 : PrimitiveRayClassCharacter K) 0)) /
              ((m - 1).factorial : ℝ)) := by ring
      _ ≤ (Real.log (q : ℝ) * (1 + r)) * (r / (1 + r)) ^ m *
            (y ^ (m - 1) * Real.exp (-y) / ((m - 1).factorial : ℝ)) := by gcongr
      _ = fac * (Real.log (q : ℝ) * (y ^ (m - 1) / (1 + r) ^ (m - 1))) * Real.exp (-y) :=
          hrearr.symm
      _ ≤ fac * (primeVonMangoldtCoeff K Set.univ N * (y ^ (m - 1) / (1 + r) ^ (m - 1))) *
            Real.exp (-y) := by gcongr
  exact hprod_ge.trans hsingle_le

/-- Elementary Bernoulli inequality: `1 - (1 + t)^(-m) ≤ m * t` for `t ≥ 0` and `m : ℕ`. -/
private theorem one_sub_inv_one_add_pow_le {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    1 - ((1 + t) ^ m)⁻¹ ≤ (m : ℝ) * t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1t : 1 ≤ 1 + t := by linarith
    have hpos : 0 < (1 + t) ^ (m + 1) := by positivity
    have hstep : ((1 + t) ^ m)⁻¹ - ((1 + t) ^ (m + 1))⁻¹ ≤ t := by
      rw [pow_succ, mul_inv]
      have hge1 : 1 ≤ (1 + t) ^ m := one_le_pow₀ h1t
      have hinv1 : ((1 + t) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      have hdiff : 1 - (1 + t)⁻¹ ≤ t := by
        rw [show 1 - (1 + t)⁻¹ = t / (1 + t) by field_simp [show (1 + t : ℝ) ≠ 0 by linarith]; ring]
        exact div_le_self ht h1t
      calc ((1 + t) ^ m)⁻¹ - ((1 + t) ^ m)⁻¹ * (1 + t)⁻¹
          = ((1 + t) ^ m)⁻¹ * (1 - (1 + t)⁻¹) := by ring
        _ ≤ 1 * t := mul_le_mul hinv1 hdiff (by
            have : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1t; linarith) zero_le_one
        _ = t := one_mul t
    push_cast
    linarith

/-- Pure real-arithmetic tail comparison: for `1 < L₀` and `10 L₀ + 40 ≤ m ≤ 51 L₀`,
`1200 * L₀ * (1 / 100)^m ≤ (1 / (12 m)) * (1 / 51)^m * exp (-2 L₀)`. -/
private theorem tail_le_half_stirling {L₀ : ℝ} {m : ℕ}
    (hL₀_gt : 1 < L₀) (hm_r_ge : 10 * L₀ + 40 ≤ (m : ℝ)) (hm_r_le : (m : ℝ) ≤ 51 * L₀) :
    1200 * L₀ * (1 / 100 : ℝ) ^ m ≤
      (1 / (12 * (m : ℝ))) * (1 / 51 : ℝ) ^ m * Real.exp (-2 * L₀) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hL₀_gt, hm_r_ge]
  have h100_51 : Real.exp (1 / 2 : ℝ) ≤ 100 / 51 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (100 / 51 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
  have hpow_ge : Real.exp ((m : ℝ) / 2) ≤ (100 / 51 : ℝ) ^ m := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le h100_51 m
    rw [← Real.exp_nat_mul] at h
    simpa [div_eq_mul_inv] using h
  have h2exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp20 : (1000000 : ℝ) ≤ Real.exp 20 := by
    have h20 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
      have h := pow_le_pow_left₀ (by norm_num) h2exp 20
      rw [← Real.exp_nat_mul] at h
      simpa using h
    linarith only [h20, show (1000000 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
  have hexp3L : (3 * L₀) ^ 2 / 2 ≤ Real.exp (3 * L₀) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 * L₀ by linarith only [hL₀_gt]) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h, hL₀_gt]
  have hratio : 14400 * (m : ℝ) * L₀ * Real.exp (2 * L₀) ≤ (100 / 51 : ℝ) ^ m := by
    calc 14400 * (m : ℝ) * L₀ * Real.exp (2 * L₀)
        ≤ 14400 * (51 * L₀) * L₀ * Real.exp (2 * L₀) := by gcongr
      _ ≤ 1000000 * ((3 * L₀) ^ 2 / 2) * Real.exp (2 * L₀) := by
          have : 14400 * (51 * L₀) * L₀ ≤ 1000000 * ((3 * L₀) ^ 2 / 2) := by nlinarith only [hL₀_gt]
          gcongr
      _ ≤ Real.exp 20 * Real.exp (3 * L₀) * Real.exp (2 * L₀) := by gcongr
      _ = Real.exp (5 * L₀ + 20) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((m : ℝ) / 2) := Real.exp_le_exp.mpr (by linarith only [hm_r_ge])
      _ ≤ (100 / 51 : ℝ) ^ m := hpow_ge
  have hmul := mul_le_mul_of_nonneg_right hratio
    (show (0 : ℝ) ≤ (1 / (12 * (m : ℝ))) * (1 / 100 : ℝ) ^ m * Real.exp (-2 * L₀) by positivity)
  have hlhs : (14400 * (m : ℝ) * L₀ * Real.exp (2 * L₀)) *
      ((1 / (12 * (m : ℝ))) * (1 / 100 : ℝ) ^ m * Real.exp (-2 * L₀)) =
      1200 * L₀ * (1 / 100 : ℝ) ^ m := by
    have hex : Real.exp (2 * L₀) * Real.exp (-2 * L₀) = 1 := by
      rw [← Real.exp_add, show 2 * L₀ + -2 * L₀ = 0 by ring, Real.exp_zero]
    calc (14400 * (m : ℝ) * L₀ * Real.exp (2 * L₀)) *
          ((1 / (12 * (m : ℝ))) * (1 / 100 : ℝ) ^ m * Real.exp (-2 * L₀))
        = (14400 * (m : ℝ) * (1 / (12 * (m : ℝ)))) * L₀ * (1 / 100 : ℝ) ^ m *
            (Real.exp (2 * L₀) * Real.exp (-2 * L₀)) := by ring
      _ = 1200 * L₀ * (1 / 100 : ℝ) ^ m := by rw [hex]; field_simp [hm_pos.ne']; ring
  have hrhs : (100 / 51 : ℝ) ^ m *
      ((1 / (12 * (m : ℝ))) * (1 / 100 : ℝ) ^ m * Real.exp (-2 * L₀)) =
      (1 / (12 * (m : ℝ))) * (1 / 51 : ℝ) ^ m * Real.exp (-2 * L₀) := by
    calc (100 / 51 : ℝ) ^ m *
          ((1 / (12 * (m : ℝ))) * (1 / 100 : ℝ) ^ m * Real.exp (-2 * L₀))
        = (1 / (12 * (m : ℝ))) * (((100 / 51 : ℝ) * (1 / 100 : ℝ)) ^ m) *
            Real.exp (-2 * L₀) := by rw [mul_pow]; ring
      _ = (1 / (12 * (m : ℝ))) * (1 / 51 : ℝ) ^ m * Real.exp (-2 * L₀) := by norm_num
  linarith only [hmul, hlhs, hrhs]

/-- Pure real-arithmetic contradiction between the upper bound `1 - β₁ < exp (-60000025 L₀)`
and the Stirling lower bound `(1 / (12 m)) * (1 / 51)^m * exp (-2 L₀) ≤ 50 m (1 - β₁)`. -/
private theorem contra_of_siegelZero_gap {L₀ β₁ : ℝ} {m : ℕ}
    (hL₀_gt : 1 < L₀) (hm_ge : 50 ≤ m) (hm_r_le : (m : ℝ) ≤ 51 * L₀)
    (hlt : 1 - β₁ < Real.exp (-60000025 * L₀))
    (hgap_lb : (1 / (12 * (m : ℝ))) * (1 / 51 : ℝ) ^ m * Real.exp (-2 * L₀) ≤
      50 * (m : ℝ) * (1 - β₁)) : False := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h51_exp : (51 : ℝ) ^ m ≤ Real.exp (306 * L₀) := by
    have h51 : (51 : ℝ) ≤ Real.exp 6 := by
      have h6 : (2 : ℝ) ^ 6 ≤ Real.exp 6 := by
        simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h2exp 6
      linarith only [h6, show (51 : ℝ) ≤ (2 : ℝ) ^ 6 by norm_num]
    calc (51 : ℝ) ^ m ≤ (Real.exp 6) ^ m := pow_le_pow_left₀ (by norm_num) h51 m
      _ = Real.exp ((m : ℝ) * 6) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (306 * L₀) := Real.exp_le_exp.mpr (by linarith only [hm_r_le])
  have h600_exp : 600 * (m : ℝ) ^ 2 ≤ Real.exp (25 * L₀) := by
    have h21 : (2000000 : ℝ) ≤ Real.exp 21 := by
      have h := pow_le_pow_left₀ (by norm_num) h2exp 21
      rw [← Real.exp_nat_mul] at h
      have h21' : ((21 : ℕ) : ℝ) * 1 = 21 := by norm_num
      rw [h21'] at h
      linarith only [h, show (2000000 : ℝ) ≤ (2 : ℝ) ^ 21 by norm_num]
    have hL2 : L₀ ^ 2 ≤ Real.exp (4 * L₀) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 * L₀ by linarith only [hL₀_gt]) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      nlinarith only [h, hL₀_gt]
    calc 600 * (m : ℝ) ^ 2 ≤ 600 * (51 * L₀) ^ 2 := by gcongr
      _ ≤ 2000000 * L₀ ^ 2 := by nlinarith only [hL₀_gt]
      _ ≤ Real.exp (21 * L₀) * Real.exp (4 * L₀) := by
          have h21L : Real.exp 21 ≤ Real.exp (21 * L₀) :=
            Real.exp_le_exp.mpr (by linarith only [hL₀_gt])
          exact mul_le_mul (h21.trans h21L) hL2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (25 * L₀) := by rw [← Real.exp_add]; congr 1; ring
  have hprod_lt : 600 * (m : ℝ) ^ 2 * (51 : ℝ) ^ m * Real.exp (2 * L₀) * (1 - β₁) < 1 := by
    have h1 : 600 * (m : ℝ) ^ 2 * (51 : ℝ) ^ m * Real.exp (2 * L₀) ≤ Real.exp (333 * L₀) := by
      calc 600 * (m : ℝ) ^ 2 * (51 : ℝ) ^ m * Real.exp (2 * L₀)
          ≤ Real.exp (25 * L₀) * Real.exp (306 * L₀) * Real.exp (2 * L₀) := by gcongr
        _ = Real.exp (333 * L₀) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (333 * L₀) * Real.exp (-60000025 * L₀) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]; linarith only [hL₀_gt]
    calc 600 * (m : ℝ) ^ 2 * (51 : ℝ) ^ m * Real.exp (2 * L₀) * (1 - β₁)
        < 600 * (m : ℝ) ^ 2 * (51 : ℝ) ^ m * Real.exp (2 * L₀) * Real.exp (-60000025 * L₀) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
      _ ≤ Real.exp (333 * L₀) * Real.exp (-60000025 * L₀) := by gcongr
      _ ≤ 1 := h2
  have hprod_ge1 : 1 ≤ 600 * (m : ℝ) ^ 2 * (51 : ℝ) ^ m * Real.exp (2 * L₀) * (1 - β₁) := by
    have hmul := mul_le_mul_of_nonneg_left hgap_lb
      (show (0 : ℝ) ≤ 12 * (m : ℝ) * (51 : ℝ) ^ m * Real.exp (2 * L₀) by positivity)
    have hl : (12 * (m : ℝ) * (51 : ℝ) ^ m * Real.exp (2 * L₀)) *
        ((1 / (12 * (m : ℝ))) * (1 / 51 : ℝ) ^ m * Real.exp (-2 * L₀)) = 1 := by
      have h51 : (51 : ℝ) ^ m * (1 / 51 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      have hex : Real.exp (2 * L₀) * Real.exp (-2 * L₀) = 1 := by
        rw [← Real.exp_add, show 2 * L₀ + -2 * L₀ = 0 by ring, Real.exp_zero]
      calc (12 * (m : ℝ) * (51 : ℝ) ^ m * Real.exp (2 * L₀)) *
            ((1 / (12 * (m : ℝ))) * (1 / 51 : ℝ) ^ m * Real.exp (-2 * L₀))
          = (12 * (m : ℝ) * (1 / (12 * (m : ℝ)))) * ((51 : ℝ) ^ m * (1 / 51 : ℝ) ^ m) *
              (Real.exp (2 * L₀) * Real.exp (-2 * L₀)) := by ring
        _ = 1 := by rw [h51, hex]; field_simp [hm_pos.ne']
    have hr : (12 * (m : ℝ) * (51 : ℝ) ^ m * Real.exp (2 * L₀)) * (50 * (m : ℝ) * (1 - β₁)) =
        600 * (m : ℝ) ^ 2 * (51 : ℝ) ^ m * Real.exp (2 * L₀) * (1 - β₁) := by ring
    linarith only [hmul, hl, hr]
  linarith only [hprod_lt, hprod_ge1]

/-- **Effective Siegel zero lower bound**: every real zero `β₁` of `entireHeckeL 1` satisfies
`Real.exp (-60000025 * logConductorHeight 1 0) ≤ 1 - β₁`. -/
theorem one_sub_siegelZero_ge {β₁ : ℝ}
    (hβ₁ : heckeZeroMult (1 : PrimitiveRayClassCharacter K) (β₁ : ℂ) ≠ 0) :
    Real.exp (-60000025 * logConductorHeight (1 : PrimitiveRayClassCharacter K) 0) ≤ 1 - β₁ := by
  set L₀ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter K) 0
  have hL₀_gt : 1 < L₀ := one_lt_logConductorHeight _ 0
  have hβ₁_re : 0 < β₁ ∧ β₁ < 1 := by
    simpa using re_mem_Ioo_of_heckeZeroMult_ne_zero _ hβ₁
  by_contra hlt
  push Not at hlt
  -- Case 1: there exists another zero `ρ₀ ∉ {β₁, 1 - β₁}` with `‖1 - ρ₀‖ ≤ 2`.
  by_cases hother : ∃ ρ₀ : ℂ, heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ₀ ≠ 0 ∧
      ρ₀ ≠ (β₁ : ℂ) ∧ ρ₀ ≠ ((1 - β₁ : ℝ) : ℂ) ∧ ‖(1 : ℂ) - ρ₀‖ ≤ 2
  · obtain ⟨ρ₀, hρ₀, hne₁, hne₂, hdist⟩ := hother
    have hρ₀_re := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hρ₀
    have him2 : |ρ₀.im| ≤ 2 := by
      have h := Complex.abs_im_le_norm ((1 : ℂ) - ρ₀)
      simpa using h.trans hdist
    have hLρ_le : logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im ≤ 2 * L₀ :=
      logConductorHeight_le_two_mul_zero _ him2
    have hLρ_pos : 0 < logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im :=
      lt_trans zero_lt_one (one_lt_logConductorHeight _ _)
    have hDH := deuringHeilbronn_heckeL_one hβ₁ hρ₀ hne₁ hne₂
    have hmin_le : min (1 - ρ₀.re) ρ₀.re ≤ 1 / 2 := by
      rcases le_total ρ₀.re (1 / 2) with h | h
      · exact (min_le_right _ _).trans h
      · exact (min_le_left _ _).trans (by linarith)
    have hlog_le : Real.log ((1 / 6000000000 : ℝ) /
        ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im)) ≤
        60000000 * L₀ := by
      have h1 : (1 / 60000000 : ℝ) * Real.log ((1 / 6000000000 : ℝ) /
          ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im)) ≤
          (1 / 2 : ℝ) * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im := by
        have hdiv := hDH.trans hmin_le
        exact (div_le_iff₀ hLρ_pos).mp hdiv
      linarith
    -- Compare against `1 - β₁ < exp (-60000025 * L₀)`.
    have harg_gt : Real.exp (60000000 * L₀) < (1 / 6000000000 : ℝ) /
        ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im) := by
      have h2exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h12e9 : (12000000000 : ℝ) * L₀ ≤ Real.exp (25 * L₀) := by
        have h34 : (12000000000 : ℝ) ≤ Real.exp 24 := by
          have h24 : (2 : ℝ) ^ 24 ≤ Real.exp 24 := by
            simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h2exp 24
          have h2p : (12000000000 : ℝ) ≤ (2 : ℝ) ^ 34 := by norm_num
          have : (2.7 : ℝ) ^ 24 ≤ Real.exp 24 := by
            have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h27 24
          have : (12000000000 : ℝ) ≤ (2.7 : ℝ) ^ 24 := by norm_num
          linarith
        have hLexp : L₀ ≤ Real.exp L₀ := by linarith [Real.add_one_le_exp L₀]
        have h24L : Real.exp 24 ≤ Real.exp (24 * L₀) := Real.exp_le_exp.mpr (by linarith)
        calc (12000000000 : ℝ) * L₀ ≤ Real.exp (24 * L₀) * Real.exp L₀ :=
              mul_le_mul (h34.trans h24L) hLexp (by linarith) (Real.exp_pos _).le
          _ = Real.exp (25 * L₀) := by rw [← Real.exp_add]; congr 1; ring
      have hden_lt : (1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im <
          (1 / 6000000000 : ℝ) * Real.exp (-60000000 * L₀) := by
        have hmul1 : (1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im <
            Real.exp (-60000025 * L₀) * (2 * L₀) :=
          (mul_lt_mul_of_pos_right hlt hLρ_pos).trans_le
            (mul_le_mul_of_nonneg_left hLρ_le (Real.exp_pos (-60000025 * L₀)).le)
        have h2L : 2 * L₀ ≤ (1 / 6000000000 : ℝ) * Real.exp (25 * L₀) := by linarith
        calc (1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im
            < Real.exp (-60000025 * L₀) * (2 * L₀) := hmul1
          _ ≤ Real.exp (-60000025 * L₀) * ((1 / 6000000000 : ℝ) * Real.exp (25 * L₀)) := by
              gcongr
          _ = (1 / 6000000000 : ℝ) * (Real.exp (-60000025 * L₀) * Real.exp (25 * L₀)) := by ring
          _ = (1 / 6000000000 : ℝ) * Real.exp (-60000000 * L₀) := by
              rw [← Real.exp_add]; congr 2; ring
      rw [lt_div_iff₀ (mul_pos (by linarith) hLρ_pos)]
      calc Real.exp (60000000 * L₀) *
            ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im)
          < Real.exp (60000000 * L₀) *
              ((1 / 6000000000 : ℝ) * Real.exp (-60000000 * L₀)) :=
            mul_lt_mul_of_pos_left hden_lt (Real.exp_pos _)
        _ = (1 / 6000000000 : ℝ) *
              (Real.exp (60000000 * L₀) * Real.exp (-60000000 * L₀)) := by ring
        _ = 1 / 6000000000 := by
            rw [← Real.exp_add, show 60000000 * L₀ + -60000000 * L₀ = 0 by ring,
              Real.exp_zero, mul_one]
    have hlog_gt : 60000000 * L₀ < Real.log ((1 / 6000000000 : ℝ) /
        ((1 - β₁) * logConductorHeight (1 : PrimitiveRayClassCharacter K) ρ₀.im)) := by
      rw [← Real.log_exp (60000000 * L₀)]
      exact Real.log_lt_log (Real.exp_pos _) harg_gt
    linarith
  · -- Case 2: no other zero in `‖1 - ρ‖ ≤ 2`. Use `higherVonMangoldtSum` at `r = 1/50`.
    push Not at hother
    set r : ℝ := 1 / 50
    have hr0 : 0 < r := by norm_num
    have hr1 : r ≤ 1 := by norm_num
    set m : ℕ := Nat.ceil (10 * L₀) + 40
    have hm_ge : 50 ≤ m := by
      have h10 : (10 : ℝ) ≤ (Nat.ceil (10 * L₀) : ℝ) :=
        (by linarith : (10 : ℝ) ≤ 10 * L₀).trans (Nat.le_ceil _)
      have : 10 ≤ Nat.ceil (10 * L₀) := by exact_mod_cast h10
      omega
    have hm_r_ge : 10 * L₀ + 40 ≤ (m : ℝ) := by
      have := Nat.le_ceil (10 * L₀); dsimp only [m]; push_cast; linarith
    have hm_r_le : (m : ℝ) ≤ 51 * L₀ := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 10 * L₀ by linarith)
      dsimp only [m]; push_cast; linarith
    -- `β₁` is simple and `β₁ > 1/2`, so `β₁ ≠ 1 - β₁`.
    have h1sub_small : 1 - β₁ ≤ 1 / (20000 * L₀) := by
      have h20000 : 20000 * L₀ ≤ Real.exp (60000025 * L₀) := by
        linarith [Real.add_one_le_exp (60000025 * L₀)]
      have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 20000 * L₀) h20000
      rw [← Real.exp_neg, ← one_div] at hinv
      have hneg : -(60000025 * L₀) = -60000025 * L₀ := by ring
      rw [hneg] at hinv; linarith
    have hmult1 : heckeZeroMult (1 : PrimitiveRayClassCharacter K) (β₁ : ℂ) = 1 :=
      (heckeZeroMult_one_eq_one_of_zeroFree hβ₁ (by simpa [L₀] using h1sub_small)).2
    have hβ₁_half : (1 / 2 : ℝ) < β₁ := by
      have : 1 / (20000 * L₀) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hne_pair : (β₁ : ℂ) ≠ ((1 - β₁ : ℝ) : ℂ) := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    -- Evaluate `Re (higherVonMangoldtSum K m r 0)` via `higherVonMangoldtSum_eq`.
    have hid := higherVonMangoldtSum_eq (K := K) (by omega : 2 ≤ m) hr0 0
    dsimp only at hid
    set s : ℂ := ((1 + r : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I
    have hs_real : s = ((1 + r : ℝ) : ℂ) := by simp [s]
    have hsum_norm : Summable (fun ρ : ℂ ↦
        ‖(heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) * ((r : ℂ) / (s - ρ)) ^ m‖) := by
      set B : ℝ := max (2 * ‖s‖) 1
      refine Summable.of_norm_bounded_eventually
        ((summable_heckeZeroMult_div_norm_sq (1 : PrimitiveRayClassCharacter K)).mul_left
          ((2 * r) ^ m)) ?_
      rw [Filter.eventually_cofinite]
      refine (finite_heckeZeroMult_ne_zero_norm_le
        (1 : PrimitiveRayClassCharacter K) B).subset fun ρ hρ ↦ ?_
      simp only [Set.mem_ofPred_eq, not_le, norm_norm] at hρ ⊢
      by_cases hzm : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ = 0
      · rw [hzm] at hρ; simp at hρ
      · refine ⟨hzm, ?_⟩
        by_contra hgt; push Not at hgt
        have h1 : 1 ≤ ‖ρ‖ := (le_max_right _ _).trans hgt.le
        have h2s : 2 * ‖s‖ ≤ ‖ρ‖ := (le_max_left _ _).trans hgt.le
        have hdiff : ‖ρ‖ / 2 ≤ ‖s - ρ‖ := by
          have := norm_sub_norm_le ρ s; rw [norm_sub_rev] at this; linarith
        have hpow : (‖ρ‖ / 2) ^ m ≤ ‖s - ρ‖ ^ m := pow_le_pow_left₀ (by positivity) hdiff m
        have hsq : ‖ρ‖ ^ 2 ≤ ‖ρ‖ ^ m := pow_le_pow_right₀ h1 (by omega)
        have hbd : ‖(heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) *
              ((r : ℂ) / (s - ρ)) ^ m‖ ≤
            (2 * r) ^ m * ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) / ‖ρ‖ ^ 2) := by
          rw [norm_mul, Complex.norm_natCast, norm_pow, norm_div, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr0, div_pow]
          calc (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) * (r ^ m / ‖s - ρ‖ ^ m)
              ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) *
                  (r ^ m / (‖ρ‖ / 2) ^ m) := by gcongr
            _ = (2 * r) ^ m * ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) /
                  ‖ρ‖ ^ m) := by
                rw [div_pow ‖ρ‖ 2, div_div_eq_mul_div, mul_pow]; ring
            _ ≤ (2 * r) ^ m * ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) /
                  ‖ρ‖ ^ 2) := by gcongr
        exact not_lt_of_ge hbd hρ
    set P_exc : Finset ℂ := {(β₁ : ℂ), ((1 - β₁ : ℝ) : ℂ)}
    have hsplit := hsum_norm.of_norm.sum_add_tsum_compl (s := P_exc)
    have hre_hid : (higherVonMangoldtSum K m r 0).re =
        1 - (r / (1 + r - β₁)) ^ m -
          (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ((1 - β₁ : ℝ) : ℂ) : ℝ) *
            (r / (r + β₁)) ^ m -
          (∑' ρ : ((P_exc : Set ℂ)ᶜ : Set ℂ),
            (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
              ((r : ℂ) / (s - ρ.1)) ^ m).re +
          (higherGammaZeroError K m r 0).re := by
      have h1 : (((r : ℂ) / (s - 1)) ^ m).re = 1 := by
        rw [hs_real, show ((1 + r : ℝ) : ℂ) - 1 = (r : ℂ) by push_cast; ring,
          div_self (Complex.ofReal_ne_zero.mpr hr0.ne'), one_pow, Complex.one_re]
      have hPsum : (∑ ρ ∈ P_exc, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℂ) *
            ((r : ℂ) / (s - ρ)) ^ m).re =
          (r / (1 + r - β₁)) ^ m +
            (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ((1 - β₁ : ℝ) : ℂ) : ℝ) *
              (r / (r + β₁)) ^ m := by
        rw [Finset.sum_pair hne_pair, Complex.add_re, hmult1, Nat.cast_one, one_mul, hs_real]
        have heq1 : ((r : ℂ) / (((1 + r : ℝ) : ℂ) - (β₁ : ℂ))) ^ m =
            (((r / (1 + r - β₁)) ^ m : ℝ) : ℂ) := by push_cast; rfl
        have heq2 : (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ((1 - β₁ : ℝ) : ℂ) : ℂ) *
            ((r : ℂ) / (((1 + r : ℝ) : ℂ) - ((1 - β₁ : ℝ) : ℂ))) ^ m =
            (((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ((1 - β₁ : ℝ) : ℂ) : ℝ) *
              (r / (r + β₁)) ^ m : ℝ) : ℂ) := by
          have hsub : ((1 + r : ℝ) : ℂ) - ((1 - β₁ : ℝ) : ℂ) = ((r + β₁ : ℝ) : ℂ) := by
            push_cast; ring
          rw [hsub]; push_cast; rfl
        rw [heq1, heq2, Complex.ofReal_re, Complex.ofReal_re]
      have hre_all := congrArg Complex.re hid
      rw [← hsplit] at hre_all
      simp only [Complex.add_re, Complex.sub_re, h1, hPsum] at hre_all
      linarith
    -- Bound each piece on the RHS.
    have hgap_β : 1 - (r / (1 + r - β₁)) ^ m ≤ 50 * (m : ℝ) * (1 - β₁) := by
      have heq : (r / (1 + r - β₁)) ^ m = ((1 + (1 - β₁) / r) ^ m)⁻¹ := by
        rw [← inv_pow]
        congr 1
        have h1 : 1 + (1 - β₁) / r = (1 + r - β₁) / r := by field_simp [hr0.ne']; ring
        rw [h1, inv_div]
      rw [heq]
      have ht_nn : 0 ≤ (1 - β₁) / r := div_nonneg (by linarith [hβ₁_re.2]) hr0.le
      have h := one_sub_inv_one_add_pow_le ht_nn m
      calc 1 - ((1 + (1 - β₁) / r) ^ m)⁻¹ ≤ (m : ℝ) * ((1 - β₁) / r) := h
        _ = 50 * (m : ℝ) * (1 - β₁) := by dsimp only [r]; ring
    have htail_le : ‖∑' ρ : ((P_exc : Set ℂ)ᶜ : Set ℂ),
          (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
            ((r : ℂ) / (s - ρ.1)) ^ m‖ ≤
        1200 * L₀ * (1 / 100 : ℝ) ^ m := by
      have hdom : Summable (fun ρ : ((P_exc : Set ℂ)ᶜ : Set ℂ) ↦
          (8 * (1 / 100 : ℝ) ^ m) *
            ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
              (1 + (0 - ρ.1.im) ^ 2))) :=
        ((summable_heckeZeroMult_div_one_add_sq _ 0).comp_injective
          Subtype.val_injective).mul_left _
      have hpt : ∀ ρ : ((P_exc : Set ℂ)ᶜ : Set ℂ),
          ‖(heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
              ((r : ℂ) / (s - ρ.1)) ^ m‖ ≤
            (8 * (1 / 100 : ℝ) ^ m) *
              ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
                (1 + (0 - ρ.1.im) ^ 2)) := by
        intro ρ
        by_cases hzm : heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 = 0
        · rw [hzm]; simp
        · have hne1 : ρ.1 ≠ (β₁ : ℂ) := fun h ↦ ρ.2 (by simp [P_exc, h])
          have hne2 : ρ.1 ≠ ((1 - β₁ : ℝ) : ℂ) := fun h ↦ ρ.2 (by simp [P_exc, h])
          have hgt2 : 2 < ‖(1 : ℂ) - ρ.1‖ := hother ρ.1 hzm hne1 hne2
          have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero _ hzm
          have him1 : 1 ≤ |ρ.1.im| := by
            have htri := Complex.norm_le_abs_re_add_abs_im ((1 : ℂ) - ρ.1)
            have hr1 : ((1 : ℂ) - ρ.1).re = 1 - ρ.1.re := by simp
            have hi1 : ((1 : ℂ) - ρ.1).im = -ρ.1.im := by simp
            rw [hr1, hi1, abs_of_pos (by linarith), abs_neg] at htri
            linarith
          have hnorm_ge : ‖(1 : ℂ) - ρ.1‖ ≤ ‖s - ρ.1‖ := by
            have hsq : ‖(1 : ℂ) - ρ.1‖ ^ 2 ≤ ‖s - ρ.1‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
                Complex.normSq_apply, Complex.normSq_apply, hs_real]
              have hr1 : ((1 : ℂ) - ρ.1).re = 1 - ρ.1.re := by simp
              have hi1 : ((1 : ℂ) - ρ.1).im = -ρ.1.im := by simp
              have hr2 : (((1 + r : ℝ) : ℂ) - ρ.1).re = 1 + r - ρ.1.re := by simp
              have hi2 : (((1 + r : ℝ) : ℂ) - ρ.1).im = -ρ.1.im := by simp
              rw [hr1, hi1, hr2, hi2]; nlinarith
            nlinarith [norm_nonneg ((1 : ℂ) - ρ.1), norm_nonneg (s - ρ.1)]
          have hs_pos : 0 < ‖s - ρ.1‖ := by linarith
          have hrat : r / ‖s - ρ.1‖ ≤ 1 / 100 := by
            rw [div_le_div_iff₀ hs_pos (by norm_num)]; dsimp only [r]; linarith
          have hsq_ge : (1 + (0 - ρ.1.im) ^ 2) / 2 ≤ ‖s - ρ.1‖ ^ 2 := by
            have h1 : |ρ.1.im| ≤ ‖s - ρ.1‖ := by
              have := Complex.abs_im_le_norm (s - ρ.1)
              have hi : (s - ρ.1).im = -ρ.1.im := by simp [hs_real]
              rwa [hi, abs_neg] at this
            have h2 : ρ.1.im ^ 2 ≤ ‖s - ρ.1‖ ^ 2 := by
              nlinarith [sq_abs ρ.1.im, abs_nonneg ρ.1.im]
            have h3 : (1 : ℝ) ≤ ρ.1.im ^ 2 := by
              nlinarith [sq_abs ρ.1.im, abs_nonneg ρ.1.im]
            linarith
          have hpow_split : (r / ‖s - ρ.1‖) ^ m =
              (r / ‖s - ρ.1‖) ^ (m - 2) * (r / ‖s - ρ.1‖) ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have h100 : (1 / 100 : ℝ) ^ (m - 2) = 10000 * (1 / 100 : ℝ) ^ m := by
            have hm2 : m = (m - 2) + 2 := (Nat.sub_add_cancel (by omega)).symm
            conv_rhs => rw [hm2, pow_add]
            norm_num; ring
          rw [norm_mul, Complex.norm_natCast, norm_pow, norm_div, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr0]
          have hpow_bd : (r / ‖s - ρ.1‖) ^ m ≤
              (8 * (1 / 100 : ℝ) ^ m) / (1 + (0 - ρ.1.im) ^ 2) := by
            rw [hpow_split]
            have hsq_bd : (r / ‖s - ρ.1‖) ^ 2 ≤ r ^ 2 / ((1 + (0 - ρ.1.im) ^ 2) / 2) := by
              rw [div_pow]
              exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) hsq_ge
            calc (r / ‖s - ρ.1‖) ^ (m - 2) * (r / ‖s - ρ.1‖) ^ 2
                ≤ (1 / 100 : ℝ) ^ (m - 2) * (r ^ 2 / ((1 + (0 - ρ.1.im) ^ 2) / 2)) :=
                  mul_le_mul (pow_le_pow_left₀ (by positivity) hrat (m - 2)) hsq_bd
                    (by positivity) (by positivity)
              _ = (8 * (1 / 100 : ℝ) ^ m) / (1 + (0 - ρ.1.im) ^ 2) := by
                  rw [h100]; dsimp only [r]
                  field_simp [show 1 + (0 - ρ.1.im) ^ 2 ≠ 0 by positivity]; ring
          calc (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) * (r / ‖s - ρ.1‖) ^ m
              ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) *
                  ((8 * (1 / 100 : ℝ) ^ m) / (1 + (0 - ρ.1.im) ^ 2)) := by gcongr
            _ = (8 * (1 / 100 : ℝ) ^ m) *
                  ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
                    (1 + (0 - ρ.1.im) ^ 2)) := by ring
      have hsum_c : Summable (fun ρ : ((P_exc : Set ℂ)ᶜ : Set ℂ) ↦
          ‖(heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
            ((r : ℂ) / (s - ρ.1)) ^ m‖) :=
        hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
      calc ‖∑' ρ : ((P_exc : Set ℂ)ᶜ : Set ℂ),
              (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
                ((r : ℂ) / (s - ρ.1)) ^ m‖
          ≤ ∑' ρ : ((P_exc : Set ℂ)ᶜ : Set ℂ),
              ‖(heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
                ((r : ℂ) / (s - ρ.1)) ^ m‖ := norm_tsum_le_tsum_norm hsum_c
        _ ≤ ∑' ρ : ((P_exc : Set ℂ)ᶜ : Set ℂ),
              (8 * (1 / 100 : ℝ) ^ m) *
                ((heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
                  (1 + (0 - ρ.1.im) ^ 2)) := hsum_c.tsum_le_tsum hpt hdom
        _ = (8 * (1 / 100 : ℝ) ^ m) *
              ∑' ρ : ((P_exc : Set ℂ)ᶜ : Set ℂ),
                (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℝ) /
                  (1 + (0 - ρ.1.im) ^ 2) := tsum_mul_left
        _ ≤ (8 * (1 / 100 : ℝ) ^ m) *
              ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) /
                (1 + (0 - ρ.im) ^ 2) := by
            gcongr
            have hsp := (summable_heckeZeroMult_div_one_add_sq
              (1 : PrimitiveRayClassCharacter K) 0).sum_add_tsum_compl (s := P_exc)
            have hnn : 0 ≤ ∑ ρ ∈ P_exc,
                (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ : ℝ) /
                  (1 + (0 - ρ.im) ^ 2) := Finset.sum_nonneg fun _ _ ↦ by positivity
            linarith
        _ ≤ (8 * (1 / 100 : ℝ) ^ m) * (150 * L₀) := by
            gcongr; exact tsum_heckeZeroMult_div_one_add_sq_le _ 0
        _ = 1200 * L₀ * (1 / 100 : ℝ) ^ m := by ring
    have hupper : (higherVonMangoldtSum K m r 0).re ≤
        50 * (m : ℝ) * (1 - β₁) + 1200 * L₀ * (1 / 100 : ℝ) ^ m := by
      have hγ_le := re_higherGammaZeroError_zero_nonpos (K := K) (by omega : 2 ≤ m) hr0
      have hsym_nn : 0 ≤ (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ((1 - β₁ : ℝ) : ℂ) : ℝ) *
          (r / (r + β₁)) ^ m := by positivity
      have htail_re : -(∑' ρ : ((P_exc : Set ℂ)ᶜ : Set ℂ),
          (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
            ((r : ℂ) / (s - ρ.1)) ^ m).re ≤ 1200 * L₀ * (1 / 100 : ℝ) ^ m := by
        have h := neg_le_abs ((∑' ρ : ((P_exc : Set ℂ)ᶜ : Set ℂ),
          (heckeZeroMult (1 : PrimitiveRayClassCharacter K) ρ.1 : ℂ) *
            ((r : ℂ) / (s - ρ.1)) ^ m).re)
        exact h.trans ((Complex.abs_re_le_norm _).trans htail_le)
      linarith only [hre_hid, hgap_β, hγ_le, hsym_nn, htail_re]
    have hlower := re_higherVonMangoldtSum_zero_ge (K := K) (by omega : 2 ≤ m) hr0 hr1
    have hr51 : r / (1 + r) = 1 / 51 := by dsimp only [r]; norm_num
    rw [hr51] at hlower
    have htail_half := tail_le_half_stirling hL₀_gt hm_r_ge hm_r_le
    have hgap_lb : (1 / (12 * (m : ℝ))) * (1 / 51 : ℝ) ^ m * Real.exp (-2 * L₀) ≤
        50 * (m : ℝ) * (1 - β₁) := by
      have hhalf : (1 / (6 * (m : ℝ))) * (1 / 51 : ℝ) ^ m * Real.exp (-2 * L₀) -
          (1 / (12 * (m : ℝ))) * (1 / 51 : ℝ) ^ m * Real.exp (-2 * L₀) =
          (1 / (12 * (m : ℝ))) * (1 / 51 : ℝ) ^ m * Real.exp (-2 * L₀) := by ring
      linarith only [hlower, hupper, htail_half, hhalf]
    exact contra_of_siegelZero_gap hL₀_gt hm_ge hm_r_le hlt hgap_lb

end TauCeti.LFunctions

end
