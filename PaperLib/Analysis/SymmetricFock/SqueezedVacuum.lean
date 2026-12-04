/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.OneModeSqueezer
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Squeezed Vacuum Distribution and Quantitative Moment Bounds

Exact vacuum overlap, parity and even-sector probability recurrence, exact particle-number
expectation, quantitative polynomial moment bounds, and concrete base-case and non-vacuity
witnesses for the single-mode bosonic squeezing unitary `SymmetricFock.oneModeSqueezer`:

1. **Squeezed vacuum distribution**: exact overlap
   $\langle \Omega, U_s \Omega \rangle = (1 + s^2)^{-1/4}$, exact distance identity and bound
   $\|U_s \Omega - \Omega\|^2 = 2(1 - (1 + s^2)^{-1/4}) \le s^2$, vanishing of all odd sectors,
   and exact even-sector probability recurrence.
2. **Exact expectation and quantitative moment bounds**: exact vacuum number expectation
   $\sum_n n \|(U_s \Omega)_n\|^2 = s^2$, higher vacuum moment bounds
   $\sum_n n^k \|(U_s \Omega)_n\|^2 \le 3^{k^2} s^2 (1 + s^2)^{k-1}$ for all $k \ge 1$,
   quantitative first-moment bound on $\mathcal{D}(\mathcal{N}^{1/2})$, and general shifted
   polynomial moment bounds on $\mathcal{D}(\mathcal{N}^{k/2})$.
3. **Base-case and non-vacuity witnesses**: explicit verification at $s = 0$ and $s = 1$.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Submodule TauCeti Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal

namespace SymmetricFock

open PaperLib.SymmetricFock

private lemma inner_one_one_complex : ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1 := by simp

private lemma norm_sq_annihilSector_one (Ψ : SymFock ℂ) (m : ℕ) :
    ‖annihilSector m (1 : ℂ) (Ψ (m + 1))‖ ^ 2 = ((m : ℝ) + 1) * ‖Ψ (m + 1)‖ ^ 2 := by
  rw [apply_eq_inner_oneModeBasis_smul Ψ (m + 1), map_smul, annihilSector_symPow,
    inner_one_one_complex]
  simp only [one_pow, mul_one, smul_smul, norm_smul, norm_symPow, norm_one, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
  ring

private lemma norm_sq_createSector_one (Ψ : SymFock ℂ) (m : ℕ) :
    ‖createSector m (1 : ℂ) (Ψ m)‖ ^ 2 = ((m : ℝ) + 1) * ‖Ψ m‖ ^ 2 := by
  rw [apply_eq_inner_oneModeBasis_smul Ψ m, map_smul, createSector_symPow_self, smul_smul,
    norm_smul, norm_smul, norm_symPow, norm_symPow, norm_one]
  simp only [one_pow, mul_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
  ring

private lemma add_one_pow_le_two_pow (k n : ℕ) :
    ((n : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [Nat.cast_zero, zero_add, one_pow]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k, pow_nonneg (le_refl (0 : ℝ)) k]
  · have hle : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
    calc ((n : ℝ) + 1) ^ k ≤ (2 * (n : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hle k
      _ = (2 : ℝ) ^ k * (n : ℝ) ^ k := mul_pow 2 (n : ℝ) k
      _ ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + 1) := by gcongr; linarith

/-! ### 1. Squeezed Vacuum Overlap, Sector Recurrence, and Quantitative Moment Bounds -/

section VacuumAndMoments

/-- **Explicit squeezed-vacuum overlap**:
`⟪vacuum, oneModeSqueezer s vacuum⟫_ℂ = (1 + s²) ^ (-(1/4))`. -/
theorem inner_vacuum_oneModeSqueezer_vacuum (s : ℝ) :
    ⟪(vacuum : SymFock ℂ), oneModeSqueezer s vacuum⟫_ℂ =
      (((1 + s ^ 2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
  rw [← oneModeBasis_zero, inner_oneModeBasis_oneModeSqueezer]
  congr 1
  let r := squeezeScale s
  have hr : 0 < r := squeezeScale_pos s
  have hc : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1r : 1 + r ^ 2 = 2 * Real.sqrt (1 + s ^ 2) * r := by
    have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    dsimp only [r]; rw [squeezeScale_def]; nlinarith
  have hint : ∫ x : ℝ, hermiteFunction 0 x * hermiteFunction 0 (r * x) =
      Real.sqrt (2 / (1 + r ^ 2)) := by
    rw [show (fun x : ℝ ↦ hermiteFunction 0 x * hermiteFunction 0 (r * x)) =
        fun x : ℝ ↦ Real.exp (-((1 + r ^ 2) / 2) * x ^ 2) / Real.sqrt Real.pi from
      funext fun x ↦ by
        rw [hermiteFunction_zero, hermiteFunction_zero, div_mul_div_comm,
          Real.mul_self_sqrt (Real.sqrt_nonneg Real.pi), ← Real.exp_add]; congr 2; ring,
      integral_div, integral_gaussian ((1 + r ^ 2) / 2),
      ← Real.sqrt_div (by positivity : (0 : ℝ) ≤ Real.pi / ((1 + r ^ 2) / 2))]
    congr 1; field_simp [Real.pi_pos.ne']
  rw [hint, ← Real.sqrt_mul hr.le,
    show r * (2 / (1 + r ^ 2)) = (Real.sqrt (1 + s ^ 2))⁻¹ by
      rw [h1r]; field_simp [hr.ne', hc.ne'],
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
    ← Real.rpow_mul (by positivity)]
  norm_num

/-- Exact squared distance between squeezed vacuum and vacuum:
`‖U_s Ω - Ω‖² = 2 (1 - (1 + s²)^(-1/4))`. -/
theorem norm_sq_oneModeSqueezer_vacuum_sub_vacuum_eq (s : ℝ) :
    ‖oneModeSqueezer s vacuum - vacuum‖ ^ 2 =
      2 * (1 - (1 + s ^ 2 : ℝ) ^ (-(1 / 4 : ℝ))) := by
  rw [norm_sub_sq (𝕜 := ℂ), LinearIsometryEquiv.norm_map, norm_vacuum, one_pow,
    ← inner_conj_symm (oneModeSqueezer s vacuum) vacuum, inner_vacuum_oneModeSqueezer_vacuum,
    RCLike.re_eq_complex_re, Complex.conj_ofReal, Complex.ofReal_re]
  ring

/-- Quantitative vacuum proximity bound `‖oneModeSqueezer s vacuum - vacuum‖ ^ 2 ≤ s ^ 2`. -/
theorem norm_sq_oneModeSqueezer_vacuum_sub_vacuum (s : ℝ) :
    ‖oneModeSqueezer s vacuum - vacuum‖ ^ 2 ≤ s ^ 2 := by
  rw [norm_sq_oneModeSqueezer_vacuum_sub_vacuum_eq]
  set t : ℝ := s ^ 2
  have ht : 0 ≤ t := sq_nonneg s
  have hrpow : 1 - t / 2 ≤ (1 + t) ^ (-(1 / 4 : ℝ)) := by
    by_cases h2 : 2 ≤ t
    · exact le_trans (by linarith) (Real.rpow_nonneg (by positivity) _)
    · push Not at h2
      have hhalf : 1 - t / 2 ≤ (1 + t) ^ (-(1 / 2 : ℝ)) := by
        rw [← sq_le_sq₀ (by linarith) (Real.rpow_nonneg (by positivity) _)]
        have hsq : ((1 + t) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (1 + t) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div]
          norm_num [Real.rpow_neg_one]
        rw [hsq, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg t]
      exact hhalf.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  linarith

private lemma annihil_add_create_oneModeSqueezer_vacuum (s : ℝ) :
    ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) •
        annihilOp (1 : ℂ)
          ⟨oneModeSqueezer s vacuum,
            oneModeSqueezer_mem_numberOpSqrt_domain s vacuum_mem_numberOpSqrt_domain⟩ +
      (s : ℂ) •
        createOp (1 : ℂ)
          ⟨oneModeSqueezer s vacuum,
            oneModeSqueezer_mem_numberOpSqrt_domain s vacuum_mem_numberOpSqrt_domain⟩ = 0 := by
  have h := oneModeSqueezer_annihilOp_one s
    ⟨oneModeSqueezer s vacuum,
      oneModeSqueezer_mem_numberOpSqrt_domain s vacuum_mem_numberOpSqrt_domain⟩
  have hsub : (⟨(oneModeSqueezer s).symm (oneModeSqueezer s vacuum),
      oneModeSqueezer_symm_mem_numberOpSqrt_domain s
        (oneModeSqueezer_mem_numberOpSqrt_domain s vacuum_mem_numberOpSqrt_domain)⟩ :
      (annihilOp (1 : ℂ)).domain) = ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ :=
    Subtype.ext ((oneModeSqueezer s).symm_apply_apply vacuum)
  change oneModeSqueezer s (annihilOp (1 : ℂ)
      ⟨(oneModeSqueezer s).symm (oneModeSqueezer s vacuum),
        oneModeSqueezer_symm_mem_numberOpSqrt_domain s
          (oneModeSqueezer_mem_numberOpSqrt_domain s vacuum_mem_numberOpSqrt_domain)⟩) = _ at h
  rw [hsub, annihilOp_vacuum, map_zero] at h
  exact h.symm

/-- Every odd-particle sector of the squeezed vacuum `oneModeSqueezer s vacuum` vanishes. -/
theorem oneModeSqueezer_vacuum_odd (s : ℝ) (m : ℕ) :
    oneModeSqueezer s vacuum (2 * m + 1) = 0 := by
  have hrel := annihil_add_create_oneModeSqueezer_vacuum s
  have hc : ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  induction m with
  | zero =>
    have h0 := congrArg (fun Ψ : SymFock ℂ ↦ Ψ 0) hrel
    change ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) •
        annihilSector 0 (1 : ℂ) (oneModeSqueezer s vacuum 1) + (s : ℂ) • 0 = 0 at h0
    rw [smul_zero, add_zero] at h0
    have hnorm := norm_sq_annihilSector_one (oneModeSqueezer s vacuum) 0
    rw [(smul_eq_zero.mp h0).resolve_left hc, norm_zero] at hnorm
    exact norm_eq_zero.mp (by nlinarith)
  | succ k ih =>
    have hsec := congrArg (fun Ψ : SymFock ℂ ↦ Ψ (2 * k + 2)) hrel
    change ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) •
        annihilSector (2 * k + 2) (1 : ℂ) (oneModeSqueezer s vacuum (2 * k + 3)) +
      (s : ℂ) • createSector (2 * k + 1) (1 : ℂ) (oneModeSqueezer s vacuum (2 * k + 1)) = 0 at hsec
    rw [ih, map_zero, smul_zero, add_zero] at hsec
    have hnorm := norm_sq_annihilSector_one (oneModeSqueezer s vacuum) (2 * k + 2)
    rw [(smul_eq_zero.mp hsec).resolve_left hc, norm_zero] at hnorm
    have hpos : (0 : ℝ) < (2 * k + 2 : ℕ) + 1 := by positivity
    rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))

/-- Zeroth-sector probability of the squeezed vacuum:
`‖oneModeSqueezer s vacuum 0‖ ^ 2 = (√(1 + s²))⁻¹`. -/
theorem norm_sq_oneModeSqueezer_vacuum_zero (s : ℝ) :
    ‖oneModeSqueezer s vacuum 0‖ ^ 2 = (Real.sqrt (1 + s ^ 2))⁻¹ := by
  rw [norm_apply_eq_norm_inner_oneModeBasis, oneModeBasis_zero,
    inner_vacuum_oneModeSqueezer_vacuum, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  norm_num

/-- Exact even-sector probability recurrence for the squeezed vacuum:
`‖(U_s Ω)_{2(m+1)}‖² = ((2m + 1)/(2m + 2)) (s²/(1 + s²)) ‖(U_s Ω)_{2m}‖²`. -/
theorem norm_sq_oneModeSqueezer_vacuum_even_succ (s : ℝ) (m : ℕ) :
    ‖oneModeSqueezer s vacuum (2 * (m + 1))‖ ^ 2 =
      ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (s ^ 2 / (1 + s ^ 2)) *
        ‖oneModeSqueezer s vacuum (2 * m)‖ ^ 2 := by
  have hrel := congrArg (fun Ψ : SymFock ℂ ↦ Ψ (2 * m + 1))
    (annihil_add_create_oneModeSqueezer_vacuum s)
  change ((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) •
      annihilSector (2 * m + 1) (1 : ℂ) (oneModeSqueezer s vacuum ((2 * m + 1) + 1)) +
    (s : ℂ) • createSector (2 * m) (1 : ℂ) (oneModeSqueezer s vacuum (2 * m)) = 0 at hrel
  have hnorm := congrArg (fun v ↦ ‖v‖ ^ 2) (eq_neg_of_add_eq_zero_left hrel)
  simp only [norm_neg, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + s ^ 2)] at hnorm
  rw [norm_sq_annihilSector_one, norm_sq_createSector_one] at hnorm
  push_cast at hnorm
  have hpos1 : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have hpos2 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
  field_simp [hpos1.ne', hpos2.ne']; linarith

private lemma norm_sq_annihilOp_one (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    ‖annihilOp (1 : ℂ) Ψ‖ ^ 2 = ∑' n : ℕ, (n : ℝ) * ‖Ψ.1 n‖ ^ 2 := by
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (annihilOp (1 : ℂ) Ψ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  rw [hlp, ((mem_numberOpSqrt_domain_iff _).mp Ψ.2).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  exact tsum_congr fun n ↦ by
    change ‖annihilSector n (1 : ℂ) (Ψ.1 (n + 1))‖ ^ 2 = _
    rw [norm_sq_annihilSector_one, Nat.cast_add, Nat.cast_one]

/-- **Exact squeezed-vacuum particle number expectation**:
`∑' n, n * ‖oneModeSqueezer s vacuum n‖ ^ 2 = s ^ 2`. -/
theorem tsum_mul_norm_sq_oneModeSqueezer_vacuum (s : ℝ) :
    ∑' n : ℕ, (n : ℝ) * ‖oneModeSqueezer s vacuum n‖ ^ 2 = s ^ 2 := by
  have hdom := oneModeSqueezer_mem_numberOpSqrt_domain s vacuum_mem_numberOpSqrt_domain
  have ha := annihilOp_one_oneModeSqueezer s ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩
  have hnorm := norm_sq_annihilOp_one ⟨oneModeSqueezer s vacuum, hdom⟩
  change ‖annihilOp (1 : ℂ) ⟨oneModeSqueezer s vacuum, hdom⟩‖ ^ 2 =
      ∑' n : ℕ, (n : ℝ) * ‖oneModeSqueezer s vacuum n‖ ^ 2 at hnorm
  change annihilOp (1 : ℂ) ⟨oneModeSqueezer s vacuum, hdom⟩ =
      oneModeSqueezer s (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) •
        annihilOp (1 : ℂ) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ -
        (s : ℂ) • createOp (1 : ℂ) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩) at ha
  have hvac_cr : ‖createOp (1 : ℂ) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩‖ ^ 2 =
      ‖annihilOp (1 : ℂ) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩‖ ^ 2 +
        ‖(1 : ℂ)‖ ^ 2 * ‖(vacuum : SymFock ℂ)‖ ^ 2 :=
    norm_sq_createOp (1 : ℂ) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩
  rw [← hnorm, ha, annihilOp_vacuum, smul_zero, zero_sub, map_neg, norm_neg,
    LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    hvac_cr, annihilOp_vacuum, norm_zero, zero_pow two_ne_zero, zero_add, norm_one, norm_vacuum]
  ring

private lemma tsum_even_of_odd_zero {f : ℕ → ℝ} (hf : Summable f)
    (hodd : ∀ m : ℕ, f (2 * m + 1) = 0) : ∑' n : ℕ, f n = ∑' m : ℕ, f (2 * m) := by
  have hev : Summable (fun m : ℕ ↦ f (2 * m)) :=
    hf.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)
  have hod : Summable (fun m : ℕ ↦ f (2 * m + 1)) :=
    hf.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)
  have hbij : HasSum (fun m : ℕ ↦ f (2 * m) + f (2 * m + 1)) (∑' n : ℕ, f n) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm (hev.add hod).norm]
    have ht2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    refine (hf.hasSum.tendsto_sum_nat.comp ht2).congr fun N ↦ ?_
    induction N with
    | zero => simp
    | succ k ih =>
      dsimp only [Function.comp_def] at ih ⊢
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]; ring
  have hodd0 : ∑' m : ℕ, f (2 * m + 1) = 0 := by simp [hodd]
  rw [← hbij.tsum_eq, hev.tsum_add hod, hodd0, add_zero]

private lemma poly_step_bound (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (x + 2) ^ k * (x + 1) - x ^ (k + 1) ≤ (3 : ℝ) ^ (k + 1) * (x ^ k + 1) := by
  have h1 : (x + 2) ^ k * (x + 1) ≤ (x + 2) ^ (k + 1) := by rw [pow_succ]; gcongr; linarith
  have h2 : (x + 2) ^ (k + 1) - x ^ (k + 1) ≤ (3 : ℝ) ^ (k + 1) * (x ^ k + 1) := by
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
      Nat.cast_one, mul_one, add_sub_cancel_right]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        x ^ j * 2 ^ (k + 1 - j) * ((k + 1).choose j : ℝ) ≤
          (1 ^ j * 2 ^ (k + 1 - j) * ((k + 1).choose j : ℝ)) * (x ^ k + 1) := fun j hj ↦ by
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hxj : x ^ j ≤ x ^ k + 1 := by
        rcases le_or_gt x 1 with hx1 | hx1
        · exact (pow_le_one₀ hx hx1).trans (by linarith [pow_nonneg hx k])
        · exact (pow_le_pow_right₀ hx1.le hjk).trans (by linarith)
      rw [one_pow, one_mul]
      nlinarith [mul_le_mul_of_nonneg_right hxj
        (by positivity : 0 ≤ (2 : ℝ) ^ (k + 1 - j) * ((k + 1).choose j : ℝ))]
    calc ∑ j ∈ Finset.range (k + 1), x ^ j * 2 ^ (k + 1 - j) * ((k + 1).choose j : ℝ)
        ≤ (∑ j ∈ Finset.range (k + 1),
            1 ^ j * 2 ^ (k + 1 - j) * ((k + 1).choose j : ℝ)) * (x ^ k + 1) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ (∑ j ∈ Finset.range (k + 2),
            1 ^ j * 2 ^ (k + 1 - j) * ((k + 1).choose j : ℝ)) * (x ^ k + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Finset.sum_range_succ (n := k + 1)]
          linarith [show (0 : ℝ) ≤ 1 ^ (k + 1) * 2 ^ (k + 1 - (k + 1)) *
            ((k + 1).choose (k + 1) : ℝ) by positivity]
      _ = (3 : ℝ) ^ (k + 1) * (x ^ k + 1) := by rw [← add_pow]; norm_num
  linarith

private lemma tsum_pow_mul_norm_sq_oneModeSqueezer_vacuum_step (k : ℕ) (s : ℝ) :
    ∑' n : ℕ, (n : ℝ) ^ (k + 1) * ‖oneModeSqueezer s vacuum n‖ ^ 2 ≤
      (3 : ℝ) ^ (k + 1) * s ^ 2 *
        ((∑' n : ℕ, (n : ℝ) ^ k * ‖oneModeSqueezer s vacuum n‖ ^ 2) + 1) := by
  let p : ℕ → ℝ := fun m ↦ ‖oneModeSqueezer s vacuum (2 * m)‖ ^ 2
  have hs_k1 := (mem_numberOpPowDomain_iff (k + 1) _).mp
    (oneModeSqueezer_mem_numberOpPowDomain (k + 1) s (vacuum_mem_numberOpPowDomain (k + 1)))
  have hs_k := (mem_numberOpPowDomain_iff k _).mp
    (oneModeSqueezer_mem_numberOpPowDomain k s (vacuum_mem_numberOpPowDomain k))
  have hs_0 : Summable (fun n : ℕ ↦ ‖oneModeSqueezer s vacuum n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (oneModeSqueezer s vacuum)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have heven_k1 : ∑' n : ℕ, (n : ℝ) ^ (k + 1) * ‖oneModeSqueezer s vacuum n‖ ^ 2 =
      ∑' m : ℕ, (2 * (m : ℝ)) ^ (k + 1) * p m := by
    rw [tsum_even_of_odd_zero hs_k1 (fun m ↦ by rw [oneModeSqueezer_vacuum_odd]; simp)]
    exact tsum_congr fun m ↦ by dsimp only [p]; push_cast; rfl
  have heven_k : ∑' n : ℕ, (n : ℝ) ^ k * ‖oneModeSqueezer s vacuum n‖ ^ 2 =
      ∑' m : ℕ, (2 * (m : ℝ)) ^ k * p m := by
    rw [tsum_even_of_odd_zero hs_k (fun m ↦ by rw [oneModeSqueezer_vacuum_odd]; simp)]
    exact tsum_congr fun m ↦ by dsimp only [p]; push_cast; rfl
  have hp_sum : Summable p := hs_0.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)
  have hp_tsum : ∑' m : ℕ, p m = 1 := by
    rw [← tsum_even_of_odd_zero hs_0 (fun m ↦ by rw [oneModeSqueezer_vacuum_odd]; simp)]
    have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (oneModeSqueezer s vacuum)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map, norm_vacuum,
      one_pow] at hlp
    exact hlp.symm
  have hsp_k1 : Summable (fun m : ℕ ↦ (2 * (m : ℝ)) ^ (k + 1) * p m) :=
    (hs_k1.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)).congr fun m ↦ by
      dsimp only [p, Function.comp_def]; push_cast; rfl
  have hsp_k : Summable (fun m : ℕ ↦ (2 * (m : ℝ)) ^ k * p m) :=
    (hs_k.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)).congr fun m ↦ by
      dsimp only [p, Function.comp_def]; push_cast; rfl
  have hshift : ∑' m : ℕ, (2 * (m : ℝ)) ^ (k + 1) * p m =
      (s ^ 2 / (1 + s ^ 2)) *
        ∑' m : ℕ, ((2 * (m : ℝ) + 2) ^ k * (2 * (m : ℝ) + 1)) * p m := by
    rw [hsp_k1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_add]
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hpos2 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
    dsimp only [p]
    rw [norm_sq_oneModeSqueezer_vacuum_even_succ s m, Nat.cast_add, Nat.cast_one,
      show 2 * ((m : ℝ) + 1) = 2 * (m : ℝ) + 2 by ring, pow_succ]
    field_simp [hpos2.ne']
  have hsp_rhs : Summable (fun m : ℕ ↦ ((2 * (m : ℝ) + 2) ^ k * (2 * (m : ℝ) + 1)) * p m) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
      nlinarith [mul_le_mul_of_nonneg_right (poly_step_bound k (by positivity : (0 : ℝ) ≤ 2 * m))
        (sq_nonneg ‖oneModeSqueezer s vacuum (2 * m)‖)])
      (hsp_k1.add ((hsp_k.add hp_sum).mul_left ((3 : ℝ) ^ (k + 1))))
  have hdiff_sum : Summable (fun m : ℕ ↦
      ((2 * (m : ℝ) + 2) ^ k * (2 * (m : ℝ) + 1) - (2 * (m : ℝ)) ^ (k + 1)) * p m) :=
    (hsp_rhs.sub hsp_k1).congr fun m ↦ by ring
  have hle_diff : ∑' m : ℕ,
        ((2 * (m : ℝ) + 2) ^ k * (2 * (m : ℝ) + 1) - (2 * (m : ℝ)) ^ (k + 1)) * p m ≤
      (3 : ℝ) ^ (k + 1) * ((∑' m : ℕ, (2 * (m : ℝ)) ^ k * p m) + 1) := by
    have h1 := Summable.tsum_le_tsum (fun m ↦ by
      nlinarith [mul_le_mul_of_nonneg_right (poly_step_bound k (by positivity : (0 : ℝ) ≤ 2 * m))
        (sq_nonneg ‖oneModeSqueezer s vacuum (2 * m)‖)])
      hdiff_sum ((hsp_k.add hp_sum).mul_left ((3 : ℝ) ^ (k + 1)))
    rwa [tsum_mul_left, hsp_k.tsum_add hp_sum, hp_tsum] at h1
  have hident : ∑' m : ℕ, (2 * (m : ℝ)) ^ (k + 1) * p m =
      s ^ 2 * ∑' m : ℕ,
        ((2 * (m : ℝ) + 2) ^ k * (2 * (m : ℝ) + 1) - (2 * (m : ℝ)) ^ (k + 1)) * p m := by
    have hsub : (∑' m : ℕ,
          ((2 * (m : ℝ) + 2) ^ k * (2 * (m : ℝ) + 1) - (2 * (m : ℝ)) ^ (k + 1)) * p m) =
        (∑' m : ℕ, ((2 * (m : ℝ) + 2) ^ k * (2 * (m : ℝ) + 1)) * p m) -
          ∑' m : ℕ, (2 * (m : ℝ)) ^ (k + 1) * p m := by
      rw [← hsp_rhs.tsum_sub hsp_k1]; exact tsum_congr fun m ↦ by ring
    have hpos : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have hmul : (1 + s ^ 2) * ∑' m : ℕ, (2 * (m : ℝ)) ^ (k + 1) * p m =
        s ^ 2 * ∑' m : ℕ, ((2 * (m : ℝ) + 2) ^ k * (2 * (m : ℝ) + 1)) * p m := by
      rw [hshift, ← mul_assoc, mul_div_cancel₀ _ hpos.ne']
    rw [hsub]; linarith
  rw [heven_k1, heven_k, hident]
  nlinarith [mul_le_mul_of_nonneg_left hle_diff (sq_nonneg s)]

/-- **Quantitative higher moment bound for the squeezed vacuum**: for every `k ≥ 1` and `s : ℝ`,
`∑' n, n^k * ‖(U_s Ω)_n‖² ≤ 3^(k²) * s² * (1 + s²)^(k - 1)`. -/
theorem tsum_pow_mul_norm_sq_oneModeSqueezer_vacuum_le (k : ℕ) (hk : 1 ≤ k) (s : ℝ) :
    ∑' n : ℕ, (n : ℝ) ^ k * ‖oneModeSqueezer s vacuum n‖ ^ 2 ≤
      (3 : ℝ) ^ (k ^ 2) * s ^ 2 * (1 + s ^ 2) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp only [Nat.zero_add, pow_one, one_pow, Nat.sub_self, pow_zero, mul_one]
    rw [tsum_mul_norm_sq_oneModeSqueezer_vacuum]; nlinarith [sq_nonneg s]
  | succ m ih =>
    have hih := ih (Nat.le_add_left 1 m)
    simp only [Nat.add_sub_cancel] at hih ⊢
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ ((m + 1) ^ 2) * (1 + s ^ 2) ^ m :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (by linarith [sq_nonneg s]))
    have hadd : (∑' n : ℕ, (n : ℝ) ^ (m + 1) * ‖oneModeSqueezer s vacuum n‖ ^ 2) + 1 ≤
        (3 : ℝ) ^ ((m + 1) ^ 2) * (1 + s ^ 2) ^ (m + 1) := by
      rw [pow_succ (1 + s ^ 2) m]; nlinarith
    have h3 : (3 : ℝ) ^ ((m + 2) + (m + 1) ^ 2) ≤ (3 : ℝ) ^ ((m + 2) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    calc ∑' n : ℕ, (n : ℝ) ^ (m + 1 + 1) * ‖oneModeSqueezer s vacuum n‖ ^ 2
        ≤ (3 : ℝ) ^ (m + 2) * s ^ 2 *
            ((∑' n : ℕ, (n : ℝ) ^ (m + 1) * ‖oneModeSqueezer s vacuum n‖ ^ 2) + 1) :=
          tsum_pow_mul_norm_sq_oneModeSqueezer_vacuum_step (m + 1) s
      _ ≤ (3 : ℝ) ^ (m + 2) * s ^ 2 * ((3 : ℝ) ^ ((m + 1) ^ 2) * (1 + s ^ 2) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hadd (by positivity)
      _ = (3 : ℝ) ^ ((m + 2) + (m + 1) ^ 2) * s ^ 2 * (1 + s ^ 2) ^ (m + 1) := by
          rw [pow_add]; ring
      _ ≤ (3 : ℝ) ^ ((m + 2) ^ 2) * s ^ 2 * (1 + s ^ 2) ^ (m + 1) := by gcongr

/-- **Quantitative first-moment bound** for arbitrary `Ψ ∈ (numberOpSqrt (H := ℂ)).domain`:
`∑' n, n ‖(U_s Ψ)_n‖² ≤ (√(1 + s²) + |s|)² (∑' n, n ‖Ψ_n‖²) + |s|(√(1 + s²) + |s|) ‖Ψ‖²`. -/
theorem tsum_mul_norm_sq_oneModeSqueezer_le (s : ℝ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    ∑' n : ℕ, (n : ℝ) * ‖oneModeSqueezer s Ψ n‖ ^ 2 ≤
      (Real.sqrt (1 + s ^ 2) + |s|) ^ 2 * (∑' n : ℕ, (n : ℝ) * ‖Ψ n‖ ^ 2) +
        |s| * (Real.sqrt (1 + s ^ 2) + |s|) * ‖Ψ‖ ^ 2 := by
  let Φ : (numberOpSqrt (H := ℂ)).domain := ⟨Ψ, hΨ⟩
  have hcr : ‖createOp (1 : ℂ) Φ‖ ^ 2 = ‖annihilOp (1 : ℂ) Φ‖ ^ 2 + ‖Ψ‖ ^ 2 := by
    have h := norm_sq_createOp (1 : ℂ) Φ
    simpa only [norm_one, one_pow, one_mul] using h
  have hU := norm_sq_annihilOp_one
    ⟨oneModeSqueezer s Ψ, oneModeSqueezer_mem_numberOpSqrt_domain s hΨ⟩
  have hP := norm_sq_annihilOp_one Φ
  have ha := annihilOp_one_oneModeSqueezer s Φ
  change ‖annihilOp (1 : ℂ) ⟨oneModeSqueezer s Ψ,
      oneModeSqueezer_mem_numberOpSqrt_domain s hΨ⟩‖ ^ 2 =
    ∑' n : ℕ, (n : ℝ) * ‖oneModeSqueezer s Ψ n‖ ^ 2 at hU
  change ‖annihilOp (1 : ℂ) Φ‖ ^ 2 = ∑' n : ℕ, (n : ℝ) * ‖Ψ n‖ ^ 2 at hP
  change annihilOp (1 : ℂ) ⟨oneModeSqueezer s Ψ,
      oneModeSqueezer_mem_numberOpSqrt_domain s hΨ⟩ =
    oneModeSqueezer s (((Real.sqrt (1 + s ^ 2) : ℝ) : ℂ) • annihilOp (1 : ℂ) Φ -
      (s : ℂ) • createOp (1 : ℂ) Φ) at ha
  rw [← hU, ← hP, ha, LinearIsometryEquiv.norm_map]
  set c := Real.sqrt (1 + s ^ 2)
  set A := ‖annihilOp (1 : ℂ) Φ‖
  set B := ‖createOp (1 : ℂ) Φ‖
  have htri : ‖((c : ℝ) : ℂ) • annihilOp (1 : ℂ) Φ - (s : ℂ) • createOp (1 : ℂ) Φ‖ ≤
      c * A + |s| * B :=
    (norm_sub_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hAB : 2 * A * B ≤ A ^ 2 + B ^ 2 := by nlinarith [sq_nonneg (A - B)]
  calc ‖((c : ℝ) : ℂ) • annihilOp (1 : ℂ) Φ - (s : ℂ) • createOp (1 : ℂ) Φ‖ ^ 2
      ≤ (c * A + |s| * B) ^ 2 := hsq1
    _ = c ^ 2 * A ^ 2 + |s| ^ 2 * B ^ 2 + c * |s| * (2 * A * B) := by ring
    _ ≤ c ^ 2 * A ^ 2 + |s| ^ 2 * B ^ 2 + c * |s| * (A ^ 2 + B ^ 2) := by gcongr
    _ = (c + |s|) ^ 2 * A ^ 2 + |s| * (c + |s|) * ‖Ψ‖ ^ 2 := by rw [hcr]; ring

private lemma summable_add_one_pow_of_mem_numberOpPowDomain (k : ℕ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ numberOpPowDomain k) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * ‖Ψ n‖ ^ 2) := by
  have hs0 : Summable (fun n : ℕ ↦ ‖Ψ n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp Ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((((mem_numberOpPowDomain_iff k Ψ).mp hΨ).add hs0).mul_left ((2 : ℝ) ^ k))
  nlinarith [mul_le_mul_of_nonneg_right (add_one_pow_le_two_pow k n) (sq_nonneg ‖Ψ n‖)]

private lemma tsum_add_one_pow_succ_eq_createOp (k : ℕ) {Φ : SymFock ℂ}
    (hΦ : Φ ∈ numberOpPowDomain (k + 1)) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖Φ n‖ ^ 2 =
      ∑' m : ℕ, (m : ℝ) ^ k *
        ‖createOp (1 : ℂ)
          ⟨Φ, numberOpPowDomain_le_numberOpSqrt (Nat.succ_le_succ (Nat.zero_le k)) hΦ⟩ m‖ ^ 2 := by
  have h0 : ‖createOp (1 : ℂ)
      ⟨Φ, numberOpPowDomain_le_numberOpSqrt (Nat.succ_le_succ (Nat.zero_le k)) hΦ⟩ 0‖ = 0 := by
    change ‖(0 : SymSector ℂ 0)‖ = 0; exact norm_zero
  have hs_cr := (mem_numberOpPowDomain_iff k _).mp (createOp_mem_numberOpPowDomain k (1 : ℂ) hΦ)
  rw [hs_cr.tsum_eq_zero_add, h0, zero_pow two_ne_zero, mul_zero, zero_add]
  refine tsum_congr fun n ↦ ?_
  change ((n : ℝ) + 1) ^ (k + 1) * ‖Φ n‖ ^ 2 =
    ((n + 1 : ℕ) : ℝ) ^ k * ‖createSector n (1 : ℂ) (Φ n)‖ ^ 2
  rw [norm_sq_createSector_one, Nat.cast_add, Nat.cast_one, pow_succ]; ring

private lemma tsum_add_one_pow_annihilOp_le (k : ℕ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ numberOpPowDomain (k + 1)) :
    ∑' m : ℕ, ((m : ℝ) + 1) ^ k *
        ‖annihilOp (1 : ℂ)
          ⟨Ψ, numberOpPowDomain_le_numberOpSqrt (Nat.succ_le_succ (Nat.zero_le k)) hΨ⟩ m‖ ^ 2 ≤
      ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖Ψ n‖ ^ 2 := by
  have hs := summable_add_one_pow_of_mem_numberOpPowDomain (k + 1) hΨ
  rw [hs.tsum_eq_zero_add]
  have hle : ∑' m : ℕ, ((m : ℝ) + 1) ^ k *
        ‖annihilOp (1 : ℂ)
          ⟨Ψ, numberOpPowDomain_le_numberOpSqrt (Nat.succ_le_succ (Nat.zero_le k)) hΨ⟩ m‖ ^ 2 ≤
      ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) + 1) ^ (k + 1) * ‖Ψ (m + 1)‖ ^ 2 :=
    Summable.tsum_le_tsum (fun m ↦ by
      change ((m : ℝ) + 1) ^ k * ‖annihilSector m (1 : ℂ) (Ψ (m + 1))‖ ^ 2 ≤ _
      rw [norm_sq_annihilSector_one, Nat.cast_add, Nat.cast_one]
      have hpow : ((m : ℝ) + 1) ^ (k + 1) ≤ ((m : ℝ) + 1 + 1) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (k + 1)
      rw [pow_succ] at hpow
      nlinarith [mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖Ψ (m + 1)‖)])
      (summable_add_one_pow_of_mem_numberOpPowDomain k
        (annihilOp_mem_numberOpPowDomain k (1 : ℂ) hΨ))
      ((summable_nat_add_iff 1).mpr hs)
  have h0 : 0 ≤ (((0 : ℕ) : ℝ) + 1) ^ (k + 1) * ‖Ψ 0‖ ^ 2 := by positivity
  linarith

private lemma tsum_add_one_pow_createOp_le (k : ℕ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ numberOpPowDomain (k + 1)) :
    ∑' m : ℕ, ((m : ℝ) + 1) ^ k *
        ‖createOp (1 : ℂ)
          ⟨Ψ, numberOpPowDomain_le_numberOpSqrt (Nat.succ_le_succ (Nat.zero_le k)) hΨ⟩ m‖ ^ 2 ≤
      (2 : ℝ) ^ k * ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖Ψ n‖ ^ 2 := by
  have hs := summable_add_one_pow_of_mem_numberOpPowDomain (k + 1) hΨ
  have hs_c := summable_add_one_pow_of_mem_numberOpPowDomain k
    (createOp_mem_numberOpPowDomain k (1 : ℂ) hΨ)
  have h0 : ‖createOp (1 : ℂ)
      ⟨Ψ, numberOpPowDomain_le_numberOpSqrt (Nat.succ_le_succ (Nat.zero_le k)) hΨ⟩ 0‖ = 0 := by
    change ‖(0 : SymSector ℂ 0)‖ = 0; exact norm_zero
  rw [hs_c.tsum_eq_zero_add, h0, zero_pow two_ne_zero, mul_zero, zero_add, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) ((summable_nat_add_iff 1).mpr hs_c) (hs.mul_left _)
  change (((n + 1 : ℕ) : ℝ) + 1) ^ k * ‖createSector n (1 : ℂ) (Ψ n)‖ ^ 2 ≤ _
  rw [norm_sq_createSector_one, Nat.cast_add, Nat.cast_one, pow_succ]
  have hpow : ((n : ℝ) + 1 + 1) ^ k ≤ (2 : ℝ) ^ k * ((n : ℝ) + 1) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
  exact (mul_le_mul_of_nonneg_right hpow
    (mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (sq_nonneg ‖Ψ n‖))).trans_eq (by ring)

private lemma tsum_add_one_pow_lincomb_le (k : ℕ) (a b : ℝ) {X Y : SymFock ℂ}
    (hX : X ∈ numberOpPowDomain k) (hY : Y ∈ numberOpPowDomain k) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖(((a : ℝ) : ℂ) • X - ((b : ℝ) : ℂ) • Y) n‖ ^ 2 ≤
      (|a| + |b|) *
        (|a| * (∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖X n‖ ^ 2) +
          |b| * (∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖Y n‖ ^ 2)) := by
  have hsX := summable_add_one_pow_of_mem_numberOpPowDomain k hX
  have hsY := summable_add_one_pow_of_mem_numberOpPowDomain k hY
  have hsXY := summable_add_one_pow_of_mem_numberOpPowDomain k
    ((numberOpPowDomain k).sub_mem ((numberOpPowDomain k).smul_mem ((a : ℝ) : ℂ) hX)
      ((numberOpPowDomain k).smul_mem ((b : ℝ) : ℂ) hY))
  have hle := Summable.tsum_le_tsum (fun n ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply]
    have htri : ‖((a : ℝ) : ℂ) • X n - ((b : ℝ) : ℂ) • Y n‖ ≤ |a| * ‖X n‖ + |b| * ‖Y n‖ :=
      (norm_sub_le _ _).trans_eq <| by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : 2 * ‖X n‖ * ‖Y n‖ ≤ ‖X n‖ ^ 2 + ‖Y n‖ ^ 2 := by
      nlinarith [sq_nonneg (‖X n‖ - ‖Y n‖)]
    have hsq : ‖((a : ℝ) : ℂ) • X n - ((b : ℝ) : ℂ) • Y n‖ ^ 2 ≤
        (|a| + |b|) * (|a| * ‖X n‖ ^ 2 + |b| * ‖Y n‖ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg a) (abs_nonneg b))]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ k)])
    hsXY (((hsX.mul_left |a|).add (hsY.mul_left |b|)).mul_left (|a| + |b|))
  rwa [tsum_mul_left, (hsX.mul_left |a|).tsum_add (hsY.mul_left |b|), tsum_mul_left,
    tsum_mul_left] at hle

/-- **Quantitative higher shifted polynomial moment bound** on `numberOpPowDomain k`:
`∑' n, (n + 1)^k ‖(U_s Ψ)_n‖² ≤ 2^(k²) (√(1 + s²) + |s|)^(2k) ∑' n, (n + 1)^k ‖Ψ_n‖²`. -/
theorem tsum_add_one_pow_mul_norm_sq_oneModeSqueezer_le (k : ℕ) (s : ℝ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ numberOpPowDomain k) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖oneModeSqueezer s Ψ n‖ ^ 2 ≤
      (2 : ℝ) ^ (k ^ 2) * (Real.sqrt (1 + s ^ 2) + |s|) ^ (2 * k) *
        ∑' n : ℕ, ((n : ℝ) + 1) ^ k * ‖Ψ n‖ ^ 2 := by
  induction k generalizing Ψ with
  | zero =>
    simp only [pow_zero, one_mul, mul_zero, zero_pow two_ne_zero]
    have hL := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (oneModeSqueezer s Ψ)
    have hR := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) Ψ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hL hR
    linarith
  | succ k ih =>
    have h1 : Ψ ∈ (numberOpSqrt (H := ℂ)).domain :=
      numberOpPowDomain_le_numberOpSqrt (Nat.succ_le_succ (Nat.zero_le k)) hΨ
    have hU := oneModeSqueezer_mem_numberOpPowDomain (k + 1) s hΨ
    have hcrU := createOp_mem_numberOpPowDomain k (1 : ℂ) hU
    have hcrΨ := createOp_mem_numberOpPowDomain k (1 : ℂ) hΨ
    have hanΨ := annihilOp_mem_numberOpPowDomain k (1 : ℂ) hΨ
    set X := createOp (1 : ℂ) ⟨Ψ, h1⟩
    set Y := annihilOp (1 : ℂ) ⟨Ψ, h1⟩
    set c := Real.sqrt (1 + s ^ 2)
    have hcr_eq : createOp (1 : ℂ)
        ⟨oneModeSqueezer s Ψ,
          numberOpPowDomain_le_numberOpSqrt (Nat.succ_le_succ (Nat.zero_le k)) hU⟩ =
        oneModeSqueezer s (((c : ℝ) : ℂ) • X - (s : ℂ) • Y) :=
      createOp_one_oneModeSqueezer s ⟨Ψ, h1⟩
    have hstep1 : ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖oneModeSqueezer s Ψ n‖ ^ 2 ≤
        ∑' m : ℕ, ((m : ℝ) + 1) ^ k *
          ‖oneModeSqueezer s (((c : ℝ) : ℂ) • X - (s : ℂ) • Y) m‖ ^ 2 := by
      rw [tsum_add_one_pow_succ_eq_createOp k hU, ← hcr_eq]
      exact Summable.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) k) (sq_nonneg _))
        ((mem_numberOpPowDomain_iff k _).mp hcrU)
        (summable_add_one_pow_of_mem_numberOpPowDomain k hcrU)
    have hlin : ((c : ℝ) : ℂ) • X - (s : ℂ) • Y ∈ numberOpPowDomain k :=
      (numberOpPowDomain k).sub_mem ((numberOpPowDomain k).smul_mem ((c : ℝ) : ℂ) hcrΨ)
        ((numberOpPowDomain k).smul_mem (s : ℂ) hanΨ)
    have hstep2 := ih hlin
    have hstep3 : ∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖(((c : ℝ) : ℂ) • X - (s : ℂ) • Y) m‖ ^ 2 ≤
        (c + |s|) ^ 2 * (2 : ℝ) ^ k * ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖Ψ n‖ ^ 2 := by
      have hlc := tsum_add_one_pow_lincomb_le k c s hcrΨ hanΨ
      rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hlc
      have hX_le := tsum_add_one_pow_createOp_le k hΨ
      have hY_le := tsum_add_one_pow_annihilOp_le k hΨ
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hS_nn : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖Ψ n‖ ^ 2 :=
        tsum_nonneg fun _ ↦ by positivity
      have hcomb : c * (∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖X m‖ ^ 2) +
            |s| * (∑' m : ℕ, ((m : ℝ) + 1) ^ k * ‖Y m‖ ^ 2) ≤
          (c + |s|) * (2 : ℝ) ^ k * ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖Ψ n‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hX_le (Real.sqrt_nonneg (1 + s ^ 2)),
          mul_le_mul_of_nonneg_left hY_le (abs_nonneg s),
          mul_le_mul_of_nonneg_right h2k (mul_nonneg (abs_nonneg s) hS_nn)]
      exact hlc.trans <| (mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq (by ring)
    have hpow2 : (2 : ℝ) ^ (k ^ 2 + k) ≤ (2 : ℝ) ^ ((k + 1) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have hS_nn : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖Ψ n‖ ^ 2 :=
      tsum_nonneg fun _ ↦ by positivity
    calc ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖oneModeSqueezer s Ψ n‖ ^ 2
        ≤ (2 : ℝ) ^ (k ^ 2) * (c + |s|) ^ (2 * k) *
            ((c + |s|) ^ 2 * (2 : ℝ) ^ k * ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖Ψ n‖ ^ 2) :=
          hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (by positivity)))
      _ = (2 : ℝ) ^ (k ^ 2 + k) * (c + |s|) ^ (2 * (k + 1)) *
            ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖Ψ n‖ ^ 2 := by
          rw [pow_add, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      _ ≤ (2 : ℝ) ^ ((k + 1) ^ 2) * (c + |s|) ^ (2 * (k + 1)) *
            ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * ‖Ψ n‖ ^ 2 := by gcongr

end VacuumAndMoments

/-! ### 2. Base-Case and Non-Vacuity Witnesses -/

section Witnesses

/-- Base-case witness at `s = 0`: `oneModeSqueezer 0` fixes the Fock vacuum. -/
theorem oneModeSqueezer_zero_vacuum :
    oneModeSqueezer 0 (vacuum : SymFock ℂ) = vacuum := by
  rw [oneModeSqueezer_zero, LinearIsometryEquiv.coe_refl, id_eq]

/-- Concrete non-vacuity witness at `s = 1`: exact squeezed-vacuum overlap `2^(-1/4)`, strict
nontriviality `U_1 Ω ≠ Ω`, unit expected particle number, and `a(1) (U_1 Ω) = - U_1 e_1`. -/
theorem oneModeSqueezer_one_vacuum_witness :
    ⟪(vacuum : SymFock ℂ), oneModeSqueezer 1 vacuum⟫_ℂ =
        (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) ∧
      oneModeSqueezer 1 (vacuum : SymFock ℂ) ≠ vacuum ∧
      (∑' n : ℕ, (n : ℝ) * ‖oneModeSqueezer 1 vacuum n‖ ^ 2 = 1) ∧
      annihilOp (1 : ℂ)
          ⟨oneModeSqueezer 1 vacuum,
            oneModeSqueezer_mem_numberOpSqrt_domain 1 vacuum_mem_numberOpSqrt_domain⟩ =
        -oneModeSqueezer 1 (oneModeBasis 1) := by
  have hov : ⟪(vacuum : SymFock ℂ), oneModeSqueezer 1 vacuum⟫_ℂ =
      (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
    rw [inner_vacuum_oneModeSqueezer_vacuum 1]; norm_num
  have hne : oneModeSqueezer 1 (vacuum : SymFock ℂ) ≠ vacuum := by
    intro h
    have h1 := hov; rw [h, inner_vacuum_self] at h1
    have hr : (1 : ℝ) = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by exact_mod_cast h1
    have hlt : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    rw [Real.rpow_zero] at hlt; linarith
  have hnum : ∑' n : ℕ, (n : ℝ) * ‖oneModeSqueezer 1 vacuum n‖ ^ 2 = 1 := by
    simpa using tsum_mul_norm_sq_oneModeSqueezer_vacuum 1
  have hann : annihilOp (1 : ℂ)
        ⟨oneModeSqueezer 1 vacuum,
          oneModeSqueezer_mem_numberOpSqrt_domain 1 vacuum_mem_numberOpSqrt_domain⟩ =
      -oneModeSqueezer 1 (oneModeBasis 1) := by
    have ha := annihilOp_one_oneModeSqueezer 1 ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩
    have hv : (⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ : (createOp (1 : ℂ)).domain) =
        ⟨oneModeBasis 0, oneModeBasis_mem_numberOpSqrt_domain 0⟩ :=
      Subtype.ext oneModeBasis_zero.symm
    have hcr : createOp (1 : ℂ) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ = oneModeBasis 1 := by
      rw [hv, createOp_one_oneModeBasis 0]; simp
    have hvac : annihilOp (1 : ℂ) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ = 0 :=
      annihilOp_vacuum (1 : ℂ)
    change annihilOp (1 : ℂ) ⟨oneModeSqueezer 1 vacuum,
        oneModeSqueezer_mem_numberOpSqrt_domain 1 vacuum_mem_numberOpSqrt_domain⟩ =
      oneModeSqueezer 1 (((Real.sqrt (1 + 1 ^ 2) : ℝ) : ℂ) •
        annihilOp (1 : ℂ) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ -
        (1 : ℂ) • createOp (1 : ℂ) ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩) at ha
    rw [ha, hvac, hcr, smul_zero, zero_sub, one_smul, map_neg]
  exact ⟨hov, hne, hnum, hann⟩

end Witnesses

end SymmetricFock
