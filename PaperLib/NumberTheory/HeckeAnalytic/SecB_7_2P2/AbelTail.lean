/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P2.HeckeEulerLog
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P2.LogDerivLimit
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P2.OscillatoryTail

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P2.UniformNewman
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.Basic

/-!
# Discrete Abel Summation on the 1-Line and Ordered Euler-Logarithm Limits

This module combines the uniform 1-line convergence of the von Mangoldt partial sums
(`LogDerivLimit`) with exact discrete Abel summation against `1 / log n` to establish:

1. `abelSum_invLog_of_tendstoUniformlyOn`: general discrete Abel summation turning uniform
   convergence `S_n(t) → L(t)` on `K ⊆ ℝ` into an explicit tail function `F_x` continuous on `K`
   with `‖F_x(t)‖ ≤ 2 * ε / log x`.
2. `unitaryEulerLogCoeff_eq_vonMangoldt_div_log`, `partialPrimePowerLogSum_sub_eq_sum_range`, and
   `unitaryEulerLogCoeff_div_cpow_eq_sub`: exact arithmetic bridge between
   `partialPrimePowerLogSum` and the von Mangoldt partial sums divided by `log n`.
3. **Theorem B.7.2.1 (2)** (`exists_tail_partialPrimePowerLogSum_of_nontrivial`): for
   `χ|_{C_K¹} ≠ 1` and compact `S ⊆ ℝ`, for every `ε > 0` there exists `x₀ > 2` and for all
   `x ≥ x₀` a continuous function `F_x` on `S` with `‖F_x(t)‖ ≤ 2 * ε / log x` such that
   `partialPrimePowerLogSum w N (1 + it) - partialPrimePowerLogSum w x (1 + it) → F_x(t)`
   uniformly on `S` as `N → ∞`.
4. **Theorem B.7.2.1 (1)** (`exists_tail_partialPrimePowerLogSum_of_normPow`): for
   `χ = |·|^{-i t₀}` and compact `S ⊆ ℝ \ {t₀}`, for every `ε > 0` there exists `x₀ > 2` and for
   all `x ≥ x₀` a continuous function `F_x` on `S` with `‖F_x(t)‖ ≤ 2 * ε / log x` such that
   `partialPrimePowerLogSum w N (1 + it) - partialPrimePowerLogSum w x (1 + it) → F_x(t) + G_x(t)`
   uniformly on `S` as `N → ∞`, where `G_x(t) = oscillatoryTail t₀ x t`.
5. **Exponential identification** (`exp_eq_of_tendsto_sum_Icc_unitaryEulerLogCoeff`,
   `tendstoUniformlyOn_partialPrimePowerLogSum_of_nontrivial`,
   `tendstoUniformlyOn_partialPrimePowerLogSum_of_normPow`): on compact `S ⊆ ℝ` (or `S ⊆ ℝ \ {t₀}`),
   `partialPrimePowerLogSum w x (1 + it)` converges uniformly to a continuous logarithm `P(t)` with
   `exp (P t) = unitaryHeckeLFunction hχ (1 + I * t)`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain NumberField PaperLib.LSeries Set
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.LSeries Topology
open scoped BigOperators NumberField Real nonZeroDivisors

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. General Discrete Abel Summation by `1 / log n` -/

/-- **General discrete Abel summation against `1 / log n`**:
suppose `S : ℕ → ℝ → ℂ` satisfies:
- `S n` is continuous on `K` for each `n`, and
- `S n → L` uniformly on `K` as `n → ∞`.
Then for every `ε > 0`, there exists `x₀ > 2` such that for all `x ≥ x₀` (with
`M = oscillatoryCutoff x`), there exists `F : ℝ → ℂ` continuous on `K` satisfying
`‖F t‖ ≤ 2 * ε / Real.log x` for all `t ∈ K` and
`∑_{k < N - M} (S (M + k) t - S (M + k - 1) t) / log (M + k) → F t` uniformly on `K`. -/
theorem abelSum_invLog_of_tendstoUniformlyOn
    {S : ℕ → ℝ → ℂ} {L : ℝ → ℂ} {K : Set ℝ}
    (hS_cont : ∀ n : ℕ, ContinuousOn (S n) K)
    (hlim : TendstoUniformlyOn S L atTop K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, 2 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let M := oscillatoryCutoff x
      ∃ F : ℝ → ℂ, ContinuousOn F K ∧
        (∀ t ∈ K, ‖F t‖ ≤ 2 * ε / Real.log x) ∧
        TendstoUniformlyOn
          (fun (N : ℕ) (t : ℝ) ↦
            ∑ k ∈ Finset.range (N - M),
              (S (M + k) t - S (M + k - 1) t) / (Real.log ((M + k : ℕ) : ℝ) : ℂ))
          F atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hlim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim (ε / 2) (half_pos hε))
  refine ⟨max 4 ((N₀ + 2 : ℕ) : ℝ), by linarith [le_max_left (4 : ℝ) ((N₀ + 2 : ℕ) : ℝ)],
    fun x hx ↦ ?_⟩
  intro M
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hxN₀ : ((N₀ + 2 : ℕ) : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hM_ge_x : x ≤ (M : ℝ) := le_oscillatoryCutoff x
  have hM3 : 3 ≤ M := three_le_oscillatoryCutoff x
  have hM_sub_ge : N₀ ≤ M - 1 := by
    have h1 : N₀ + 2 ≤ M := by exact_mod_cast hxN₀.trans hM_ge_x
    omega
  let f : ℕ → ℝ → ℂ := fun n t ↦ L t - S n t
  have hf_bound (n : ℕ) (hn : M - 1 ≤ n) (t : ℝ) (ht : t ∈ K) : ‖f n t‖ ≤ ε / 2 := by
    have h1 := hN₀ n (hM_sub_ge.trans hn) t ht
    rw [dist_eq_norm] at h1
    exact h1.le
  have hL_cont : ContinuousOn L K := by
    have hunif : TendstoUniformlyOn S L atTop K := Metric.tendstoUniformlyOn_iff.mpr hlim
    exact hunif.continuousOn (Eventually.of_forall hS_cont).frequently
  have hf_cont (n : ℕ) : ContinuousOn (f n) K := hL_cont.sub (hS_cont n)
  let u : ℕ → ℝ → ℂ := fun k t ↦
    f (M + k - 1) t *
      (((Real.log ((M + k : ℕ) : ℝ))⁻¹ - (Real.log ((M + k - 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
  have hu_norm_le (k : ℕ) (t : ℝ) (ht : t ∈ K) :
      ‖u k t‖ ≤ (ε / 2) * invLogDiff M k := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hdiff_nn : 0 ≤ invLogDiff M k := invLogDiff_nonneg hM3 k
    have habs : |(Real.log ((M + k : ℕ) : ℝ))⁻¹ - (Real.log ((M + k - 1 : ℕ) : ℝ))⁻¹| =
        invLogDiff M k := by
      have hneg : (Real.log ((M + k : ℕ) : ℝ))⁻¹ - (Real.log ((M + k - 1 : ℕ) : ℝ))⁻¹ =
          -invLogDiff M k := by rw [invLogDiff_def]; ring
      rw [hneg, abs_neg, abs_of_nonneg hdiff_nn]
    rw [habs]
    exact mul_le_mul_of_nonneg_right (hf_bound (M + k - 1) (by omega) t ht) hdiff_nn
  have hdom : Summable fun k : ℕ ↦ (ε / 2) * invLogDiff M k :=
    (hasSum_invLogDiff hM3).summable.mul_left (ε / 2)
  have hu_summable (t : ℝ) (ht : t ∈ K) : Summable fun k : ℕ ↦ u k t :=
    (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hu_norm_le k t ht)).of_norm
  let F : ℝ → ℂ := fun t ↦
    f (M - 1) t / (Real.log ((M - 1 : ℕ) : ℝ) : ℂ) + ∑' k : ℕ, u k t
  have hseries_unif : TendstoUniformlyOn
      (fun (n : ℕ) (t : ℝ) ↦ ∑ k ∈ Finset.range n, u k t)
      (fun t : ℝ ↦ ∑' k : ℕ, u k t) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have htail : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, (ε / 2) * invLogDiff M (k + n)) atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun k ↦ (ε / 2) * invLogDiff M k)
    filter_upwards [(tendsto_order.1 htail).2 δ hδ] with n hn t ht
    rw [dist_eq_norm, ← (hu_summable t ht).sum_add_tsum_nat_add n, add_sub_cancel_left]
    have hst : Summable fun k : ℕ ↦ u (k + n) t := (summable_nat_add_iff n).mpr (hu_summable t ht)
    have hdt : Summable fun k : ℕ ↦ (ε / 2) * invLogDiff M (k + n) :=
      (summable_nat_add_iff n).mpr hdom
    exact ((norm_tsum_le_tsum_norm hst.norm).trans
      (hst.norm.tsum_le_tsum (fun k ↦ hu_norm_le (k + n) t ht) hdt)).trans_lt hn
  have hF_cont : ContinuousOn F K := by
    have h1 : ContinuousOn (fun t : ℝ ↦ f (M - 1) t / (Real.log ((M - 1 : ℕ) : ℝ) : ℂ)) K :=
      (hf_cont (M - 1)).div_const _
    have h2 : ContinuousOn (fun t : ℝ ↦ ∑' k : ℕ, u k t) K := by
      refine hseries_unif.continuousOn (Eventually.of_forall fun n ↦ ?_).frequently
      induction n with
      | zero => simpa using continuousOn_const
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add ((hf_cont (M + k - 1)).mul continuousOn_const)
    exact h1.add h2
  have hlog_pos : 0 < Real.log ((M - 1 : ℕ) : ℝ) := log_oscillatoryCutoff_sub_one_pos x
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_ge : Real.log x / 2 ≤ Real.log ((M - 1 : ℕ) : ℝ) := by
    have hsqrt_le : Real.sqrt x ≤ ((M - 1 : ℕ) : ℝ) := by
      have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast, Real.sqrt_le_left (by linarith)]
      nlinarith
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hsqrt_le
    rwa [Real.log_sqrt (by linarith)] at h1
  have hF_bound : ∀ t ∈ K, ‖F t‖ ≤ 2 * ε / Real.log x := by
    intro t ht
    have h1 : ‖f (M - 1) t / (Real.log ((M - 1 : ℕ) : ℝ) : ℂ)‖ ≤
        (ε / 2) / Real.log ((M - 1 : ℕ) : ℝ) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog_pos]
      exact div_le_div_of_nonneg_right (hf_bound (M - 1) le_rfl t ht) hlog_pos.le
    have h2 : ‖∑' k : ℕ, u k t‖ ≤ (ε / 2) / Real.log ((M - 1 : ℕ) : ℝ) := by
      calc ‖∑' k : ℕ, u k t‖ ≤ ∑' k : ℕ, ‖u k t‖ := norm_tsum_le_tsum_norm (hu_summable t ht).norm
        _ ≤ ∑' k : ℕ, (ε / 2) * invLogDiff M k :=
            (hu_summable t ht).norm.tsum_le_tsum (fun k ↦ hu_norm_le k t ht) hdom
        _ = (ε / 2) * (Real.log ((M - 1 : ℕ) : ℝ))⁻¹ := by
            rw [tsum_mul_left, (hasSum_invLogDiff hM3).tsum_eq]
        _ = (ε / 2) / Real.log ((M - 1 : ℕ) : ℝ) := div_eq_mul_inv _ _ |>.symm
    calc ‖F t‖ ≤ ‖f (M - 1) t / (Real.log ((M - 1 : ℕ) : ℝ) : ℂ)‖ + ‖∑' k : ℕ, u k t‖ :=
          norm_add_le _ _
      _ ≤ (ε / 2) / Real.log ((M - 1 : ℕ) : ℝ) + (ε / 2) / Real.log ((M - 1 : ℕ) : ℝ) :=
          add_le_add h1 h2
      _ = ε / Real.log ((M - 1 : ℕ) : ℝ) := by ring
      _ ≤ ε / (Real.log x / 2) := div_le_div_of_nonneg_left hε.le (by positivity) hlog_ge
      _ = 2 * ε / Real.log x := by field_simp
  have habel (N : ℕ) (hN : M ≤ N) (t : ℝ) :
      (∑ k ∈ Finset.range (N - M),
          (S (M + k) t - S (M + k - 1) t) / (Real.log ((M + k : ℕ) : ℝ) : ℂ)) =
        f (M - 1) t / (Real.log ((M - 1 : ℕ) : ℝ) : ℂ) -
          f (N - 1) t / (Real.log ((N - 1 : ℕ) : ℝ) : ℂ) +
          ∑ k ∈ Finset.range (N - M), u k t := by
    obtain ⟨d, rfl⟩ : ∃ d, N = M + d := ⟨N - M, (Nat.add_sub_cancel' hN).symm⟩
    rw [Nat.add_sub_cancel_left]
    clear hN
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h1 : M + (d + 1) - 1 = M + d := by omega
      rw [h1]
      have hstep : S (M + d) t - S (M + d - 1) t = f (M + d - 1) t - f (M + d) t := by
        dsimp only [f]; ring
      rw [hstep]
      dsimp only [u]
      rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_inv]
      ring
  have hbdry : TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦ f (N - 1) t / (Real.log ((N - 1 : ℕ) : ℝ) : ℂ))
      (fun _ ↦ (0 : ℂ)) atTop K := by
    have hlog_inv : Tendsto (fun N : ℕ ↦ (ε / 2) * (Real.log ((N - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
      simpa using (Real.tendsto_log_atTop.comp h1).inv_tendsto_atTop.const_mul (ε / 2)
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [eventually_ge_atTop M, (tendsto_order.1 hlog_inv).2 δ hδ] with N hN hlt t ht
    rw [dist_zero_left, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hlogN : 0 < Real.log ((N - 1 : ℕ) : ℝ) := Real.log_pos (by
      have : (2 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N - 1)
      linarith)
    rw [abs_of_pos hlogN]
    calc ‖f (N - 1) t‖ / Real.log ((N - 1 : ℕ) : ℝ)
        ≤ (ε / 2) / Real.log ((N - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hf_bound (N - 1) (by omega) t ht) hlogN.le
      _ = (ε / 2) * (Real.log ((N - 1 : ℕ) : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ < δ := hlt
  have hsub_atTop : Tendsto (fun N : ℕ ↦ N - M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + M, fun n hn ↦ by omega⟩
  have hseries_N : TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦ ∑ k ∈ Finset.range (N - M), u k t)
      (fun t : ℝ ↦ ∑' k : ℕ, u k t) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff] at hseries_unif ⊢
    intro δ hδ
    exact hsub_atTop.eventually (hseries_unif δ hδ)
  have hconst_init : TendstoUniformlyOn
      (fun (_ : ℕ) (t : ℝ) ↦ f (M - 1) t / (Real.log ((M - 1 : ℕ) : ℝ) : ℂ))
      (fun t : ℝ ↦ f (M - 1) t / (Real.log ((M - 1 : ℕ) : ℝ) : ℂ)) atTop K :=
    Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ Eventually.of_forall fun _ _ _ ↦ by simpa
  have hconv := (hconst_init.sub hbdry).add hseries_N
  refine ⟨F, hF_cont, hF_bound, ?_⟩
  refine (hconv.congr_right fun t _ ↦ ?_).congr ?_
  · change (f (M - 1) t / (Real.log ((M - 1 : ℕ) : ℝ) : ℂ) - 0) + ∑' k : ℕ, u k t = F t
    simp [F]
  · filter_upwards [eventually_ge_atTop M] with N hN t _
    exact (habel N hN t).symm

/-! ### 2. Relating `unitaryEulerLogCoeff` to the von Mangoldt Norm Coefficients -/

/-- On integers `n ≥ 2`,
`unitaryEulerLogCoeff w n = normCoeff K (vonMangoldtTransform w) n / log n`. -/
theorem unitaryEulerLogCoeff_eq_vonMangoldt_div_log (w : UnitaryIdealWeight K) {n : ℕ}
    (hn : 2 ≤ n) :
    unitaryEulerLogCoeff w n =
      normCoeff K w.toIdealArithmeticFunction.vonMangoldtTransform n / (Real.log (n : ℝ) : ℂ) := by
  have hlog_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  rw [unitaryEulerLogCoeff_def, normCoeff_eq_sum_normFiber, normCoeff_eq_sum_normFiber,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hInorm : Ideal.absNorm (I : Ideal (𝓞 K)) = n := (mem_normFiber K).mp hI
  by_cases hpp : IsPrimePow (I : Ideal (𝓞 K))
  · set A : IdealPrimePower K := ⟨I, hpp⟩
    rw [unitaryEulerLogIdealWeight_of_isPrimePow w hpp,
      IdealArithmeticFunction.vonMangoldtTransform_apply,
      UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
    have hv : IdealArithmeticFunction.vonMangoldt I =
        (Real.log (Ideal.absNorm (primePowerBase A).asIdeal : ℝ) : ℂ) :=
      IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow
        (primePowerBase A).prime (primePowerExponent_pos A)
        (primePowerBase_pow_primePowerExponent A)
    rw [hv]
    have hpow : Ideal.absNorm (primePowerBase A).asIdeal ^ primePowerExponent A = n := by
      rw [← absNorm_eq_absNorm_primePowerBase_pow A]; exact hInorm
    have hlog_pow : (Real.log (n : ℝ) : ℂ) =
        (primePowerExponent A : ℂ) *
          (Real.log (Ideal.absNorm (primePowerBase A).asIdeal : ℝ) : ℂ) := by
      rw [← hpow, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
    have hlogP_ne : (Real.log (Ideal.absNorm (primePowerBase A).asIdeal : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (Real.log_pos (by linarith [two_le_absNorm_asIdeal_real (primePowerBase A)])).ne'
    have hexp_ne : (primePowerExponent A : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (primePowerExponent_pos A).ne'
    change w.1 (I : Ideal (𝓞 K)) / (primePowerExponent A : ℂ) =
      w.1 (I : Ideal (𝓞 K)) * (Real.log (Ideal.absNorm (primePowerBase A).asIdeal : ℝ) : ℂ) /
        (Real.log (n : ℝ) : ℂ)
    rw [hlog_pow]
    field_simp [hlogP_ne, hexp_ne]
  · rw [unitaryEulerLogIdealWeight_of_not_isPrimePow w hpp,
      IdealArithmeticFunction.vonMangoldtTransform_apply,
      IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow hpp, mul_zero, zero_div]

/-- For `x > 1`, `partialPrimePowerLogSum w x s` equals
`∑ n ∈ Finset.Icc 1 (⌈x⌉₊ - 1), unitaryEulerLogCoeff w n / n^s`. -/
theorem partialPrimePowerLogSum_eq_sum_Icc (w : UnitaryIdealWeight K) {x : ℝ} (hx : 1 < x)
    (s : ℂ) :
    partialPrimePowerLogSum w x s =
      ∑ n ∈ Finset.Icc 1 (⌈x⌉₊ - 1), unitaryEulerLogCoeff w n / (n : ℂ) ^ s := by
  have hceil1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  rw [sum_Icc_unitaryEulerLogCoeff_div_cpow, primePowerSummatory_apply,
    partialPrimePowerLogSum_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext A
  simp only [mem_primePowersLT_iff, mem_normLE]
  constructor
  · intro h
    have hnat : Ideal.absNorm (A : Ideal (𝓞 K)) < ⌈x⌉₊ := Nat.lt_ceil.mpr h
    exact_mod_cast (by omega : Ideal.absNorm (A : Ideal (𝓞 K)) ≤ ⌈x⌉₊ - 1)
  · intro h
    have hnat : Ideal.absNorm (A : Ideal (𝓞 K)) ≤ ⌈x⌉₊ - 1 := by exact_mod_cast h
    exact Nat.lt_ceil.mp (by omega)

/-- For `x > 2` (so `M = oscillatoryCutoff x = ⌈x⌉₊`) and `N ≥ M`, the tail prime-power log sum
`partialPrimePowerLogSum w (N : ℝ) s - partialPrimePowerLogSum w x s` equals
`∑ k ∈ Finset.range (N - M), unitaryEulerLogCoeff w (M + k) / (M + k)^s`. -/
theorem partialPrimePowerLogSum_sub_eq_sum_range (w : UnitaryIdealWeight K) {x : ℝ} (hx : 2 < x)
    {N : ℕ} (hN : oscillatoryCutoff x ≤ N) (s : ℂ) :
    partialPrimePowerLogSum w (N : ℝ) s - partialPrimePowerLogSum w x s =
      ∑ k ∈ Finset.range (N - oscillatoryCutoff x),
        unitaryEulerLogCoeff w (oscillatoryCutoff x + k) /
          ((oscillatoryCutoff x + k : ℕ) : ℂ) ^ s := by
  set M := oscillatoryCutoff x
  have hM_eq : M = ⌈x⌉₊ := oscillatoryCutoff_eq_ceil hx
  have hM3 : 3 ≤ M := three_le_oscillatoryCutoff x
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  rw [partialPrimePowerLogSum_eq_sum_Icc w hN1 s,
    partialPrimePowerLogSum_eq_sum_Icc w (by linarith) s, Nat.ceil_natCast, ← hM_eq]
  have hIcc : Finset.Icc 1 (N - 1) = Finset.Icc 1 (M - 1) ∪ Finset.Icc M (N - 1) := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (M - 1)) (Finset.Icc M (N - 1)) := by
    refine Finset.disjoint_left.mpr fun n h1 h2 ↦ ?_
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hIcc, Finset.sum_union hdisj, add_sub_cancel_left]
  refine Finset.sum_bij (fun n _ ↦ n - M) ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
  · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    exact ⟨M + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    rw [Nat.add_sub_cancel' hn.1]

/-- For `n ≥ 2`, `unitaryEulerLogCoeff w n / n^s` equals the `n`-th step of the von Mangoldt
partial sums divided by `log n`. -/
theorem unitaryEulerLogCoeff_div_cpow_eq_sub (w : UnitaryIdealWeight K) {n : ℕ}
    (hn : 2 ≤ n) (s : ℂ) :
    unitaryEulerLogCoeff w n / (n : ℂ) ^ s =
      (idealSummatory K
          (fun I ↦ w.toIdealArithmeticFunction.vonMangoldtTransform I /
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) (n : ℝ) -
        idealSummatory K
          (fun I ↦ w.toIdealArithmeticFunction.vonMangoldtTransform I /
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) ((n - 1 : ℕ) : ℝ)) /
        (Real.log (n : ℝ) : ℂ) := by
  have hstep : idealSummatory K
        (fun I ↦ w.toIdealArithmeticFunction.vonMangoldtTransform I /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) (n : ℝ) -
      idealSummatory K
        (fun I ↦ w.toIdealArithmeticFunction.vonMangoldtTransform I /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) ((n - 1 : ℕ) : ℝ) =
      normCoeff K w.toIdealArithmeticFunction.vonMangoldtTransform n / (n : ℂ) ^ s := by
    rw [idealSummatory_eq_sum_Icc_normCoeff, idealSummatory_eq_sum_Icc_normCoeff,
      Nat.floor_natCast, Nat.floor_natCast]
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, add_sub_cancel_right]
    rw [normCoeff_eq_sum_normFiber, normCoeff_eq_sum_normFiber, Finset.sum_div]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [(mem_normFiber K).mp hI]
  rw [hstep, unitaryEulerLogCoeff_eq_vonMangoldt_div_log w hn]
  ring

/-! ### 3. Theorem B.7.2.1 — Tail Abel Summation on the 1-Line -/

/-- Continuity in `t : ℝ` of `idealSummatory K (fun I ↦ f I / N(I)^{1 + it}) x`. -/
private lemma continuous_idealSummatory_div_cpow (f : IdealArithmeticFunction K) (x : ℝ) :
    Continuous fun t : ℝ ↦
      idealSummatory K
        (fun I ↦ f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ))) x := by
  simp_rw [idealSummatory_apply]
  refine Finset.induction_on (idealsLE K x) continuous_const fun I T hI ih ↦ ?_
  simp_rw [Finset.sum_insert hI]
  have hpos : (0 : ℝ) < Ideal.absNorm (I : Ideal (𝓞 K)) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      ((Ideal.absNorm_eq_zero_iff (I := (I : Ideal (𝓞 K)))).not.mpr
        (nonZeroDivisors.coe_ne_zero I)))
  have hcpow : Continuous fun t : ℝ ↦
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ)) :=
    continuous_const.cpow (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
      (fun _ ↦ Or.inl (by simpa using hpos))
  have hne : ∀ t : ℝ, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ)) ≠ 0 :=
    fun t ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))
  exact (continuous_const.div hcpow hne).add ih

/-- **Theorem B.7.2.1 (2)** (nontrivial on `C_K¹`):
for any unitary Hecke character `χ` nontrivial on `C_K¹`, any compact `S ⊆ ℝ`, and every `ε > 0`,
there exists `x₀ > 2` such that for every `x ≥ x₀` there is a continuous function `F : ℝ → ℂ` on
`S` with `‖F t‖ ≤ 2 * ε / Real.log x` for all `t ∈ S`, and the prime-power tail
`partialPrimePowerLogSum w N (1 + it) - partialPrimePowerLogSum w x (1 + it)`
converges uniformly on `S` to `F t` as `N → ∞`. -/
theorem exists_tail_partialPrimePowerLogSum_of_nontrivial
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ)))
    {S : Set ℝ} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, 2 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∃ F : ℝ → ℂ, ContinuousOn F S ∧
        (∀ t ∈ S, ‖F t‖ ≤ 2 * ε / Real.log x) ∧
        TendstoUniformlyOn
          (fun (N : ℕ) (t : ℝ) ↦
            partialPrimePowerLogSum (unitaryHeckeWeight χ hχ) (N : ℝ) (1 + Complex.I * (t : ℂ)) -
              partialPrimePowerLogSum (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)))
          F atTop S := by
  set w := unitaryHeckeWeight χ hχ
  have hv := tendstoUniformlyOn_vonMangoldt_one_add_mul_I_of_nontrivial hχ hnt hS
  have hv_nat : TendstoUniformlyOn
      (fun (n : ℕ) (t : ℝ) ↦
        idealSummatory K
          (fun I ↦ w.toIdealArithmeticFunction.vonMangoldtTransform I /
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ))) (n : ℝ))
      (fun t : ℝ ↦
        -deriv (unitaryHeckeLFunction hχ) (1 + Complex.I * (t : ℂ)) /
          unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)))
      atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hv ⊢
    intro δ hδ
    exact tendsto_natCast_atTop_atTop.eventually (hv δ hδ)
  obtain ⟨x₀, hx₀, habel⟩ := abelSum_invLog_of_tendstoUniformlyOn
    (fun n ↦ (continuous_idealSummatory_div_cpow _ (n : ℝ)).continuousOn) hv_nat hε
  refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩
  obtain ⟨F, hF_cont, hF_bd, hF_lim⟩ := habel x hx
  refine ⟨F, hF_cont, hF_bd, ?_⟩
  refine hF_lim.congr ?_
  filter_upwards [eventually_ge_atTop (oscillatoryCutoff x)] with N hN t _
  have hM3 : 3 ≤ oscillatoryCutoff x := three_le_oscillatoryCutoff x
  change (∑ k ∈ Finset.range (N - oscillatoryCutoff x),
        (idealSummatory K
            (fun I ↦ w.toIdealArithmeticFunction.vonMangoldtTransform I /
              (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ)))
            ((oscillatoryCutoff x + k : ℕ) : ℝ) -
          idealSummatory K
            (fun I ↦ w.toIdealArithmeticFunction.vonMangoldtTransform I /
              (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ)))
            ((oscillatoryCutoff x + k - 1 : ℕ) : ℝ)) /
          (Real.log ((oscillatoryCutoff x + k : ℕ) : ℝ) : ℂ)) =
    partialPrimePowerLogSum w (N : ℝ) (1 + Complex.I * (t : ℂ)) -
      partialPrimePowerLogSum w x (1 + Complex.I * (t : ℂ))
  rw [partialPrimePowerLogSum_sub_eq_sum_range w (hx₀.trans_le hx) hN]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (unitaryEulerLogCoeff_div_cpow_eq_sub w (by omega) (1 + Complex.I * (t : ℂ))).symm

/-- **Theorem B.7.2.1 (1)** (`χ = |·|^{-i t₀}`):
for `χ = HeckeCharacter.normPow K (-(I * t₀))`, any compact `S ⊆ ℝ` with `t₀ ∉ S`, and every
`ε > 0`, there exists `x₀ > 2` such that for every `x ≥ x₀` there is a continuous function
`F : ℝ → ℂ` on `S` with `‖F t‖ ≤ 2 * ε / Real.log x` for all `t ∈ S`, and the prime-power tail
`partialPrimePowerLogSum w N (1 + it) - partialPrimePowerLogSum w x (1 + it)`
converges uniformly on `S` to `F t + oscillatoryTail t₀ x t` as `N → ∞`. -/
theorem exists_tail_partialPrimePowerLogSum_of_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))))
    {S : Set ℝ} (hS : IsCompact S) (hSt₀ : t₀ ∉ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, 2 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∃ F : ℝ → ℂ, ContinuousOn F S ∧
        (∀ t ∈ S, ‖F t‖ ≤ 2 * ε / Real.log x) ∧
        TendstoUniformlyOn
          (fun (N : ℕ) (t : ℝ) ↦
            partialPrimePowerLogSum (unitaryHeckeWeight χ hχ) (N : ℝ) (1 + Complex.I * (t : ℂ)) -
              partialPrimePowerLogSum (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)))
          (fun t : ℝ ↦ F t + oscillatoryTail t₀ x t) atTop S := by
  set w := unitaryHeckeWeight χ hχ
  obtain ⟨Ω, R, hΩ, hcov, hR_diff, hR_eq⟩ :=
    exists_isOpen_differentiableOn_neg_logDeriv_dedekindZeta_sub K
  set S' : Set ℝ := (fun t : ℝ ↦ t - t₀) '' S
  have hS' : IsCompact S' := hS.image (continuous_id.sub continuous_const)
  have h0S' : (0 : ℝ) ∉ S' := by
    rintro ⟨t, ht, h0⟩
    have heq : t₀ = t := by linarith
    exact hSt₀ (heq ▸ ht)
  have hv0 :=
    tendstoUniformlyOn_vonMangoldt_dedekindZeta_one_add_mul_I hΩ hcov hR_diff hR_eq hS' h0S'
  have hshift_sum (y : ℝ) (t : ℝ) :
      idealSummatory K
          (fun I ↦ w.toIdealArithmeticFunction.vonMangoldtTransform I /
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ))) y =
        idealSummatory K
          (fun I ↦ IdealArithmeticFunction.vonMangoldt I /
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * ((t - t₀ : ℝ) : ℂ))) y := by
    simp only [idealSummatory_apply]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hpos : (0 : ℝ) < Ideal.absNorm (I : Ideal (𝓞 K)) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        ((Ideal.absNorm_eq_zero_iff (I := (I : Ideal (𝓞 K)))).not.mpr
          (nonZeroDivisors.coe_ne_zero I)))
    have hI_ne : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    have hw_val : w.1 (I : Ideal (𝓞 K)) =
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (Complex.I * (t₀ : ℂ)) := by
      have hw_eq : w = UnitaryIdealWeight.normTwist (-(Complex.I * (t₀ : ℂ))) (by simp) 1 := by
        dsimp only [w]
        subst ht₀
        exact unitaryHeckeWeight_normPow_neg_I_mul t₀
      rw [hw_eq, UnitaryIdealWeight.val_normTwist, MultiplicativeIdealWeight.normTwist_apply,
        neg_neg, UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply,
        ite_eq_right (show (I : Ideal (𝓞 K)) ≠ ⊥ by
          rw [← Ideal.zero_eq_bot]; exact nonZeroDivisors.coe_ne_zero I), one_mul]
    simp only [IdealArithmeticFunction.vonMangoldtTransform_apply,
      UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, hw_val]
    have hexp_eq : (1 : ℂ) + Complex.I * ((t - t₀ : ℝ) : ℂ) =
        (1 + Complex.I * (t : ℂ)) - Complex.I * (t₀ : ℂ) := by push_cast; ring
    rw [hexp_eq, Complex.cpow_sub _ _ hI_ne, div_div_eq_mul_div,
      mul_comm _ (IdealArithmeticFunction.vonMangoldt I)]
  let g : ℕ → ℝ → ℂ := fun n t ↦
    (1 - (n : ℂ) ^ (Complex.I * ((t₀ - t : ℝ) : ℂ))) / (Complex.I * ((t₀ - t : ℝ) : ℂ))
  let Sfn : ℕ → ℝ → ℂ := fun n t ↦
    idealSummatory K
        (fun I ↦ w.toIdealArithmeticFunction.vonMangoldtTransform I /
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ))) (n : ℝ) +
      g n t
  have hSfn_lim : TendstoUniformlyOn Sfn (fun t : ℝ ↦ R (1 + Complex.I * ((t - t₀ : ℝ) : ℂ)))
      atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hv0 ⊢
    intro δ hδ
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (hv0 δ hδ)] with n hn t ht
    have h1 := hn (t - t₀) ⟨t, ht, rfl⟩
    have heq : Sfn n t =
        idealSummatory K
          (fun I ↦ IdealArithmeticFunction.vonMangoldt I /
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * ((t - t₀ : ℝ) : ℂ))) (n : ℝ) -
        (1 - ((n : ℝ) : ℂ) ^ (-(Complex.I * ((t - t₀ : ℝ) : ℂ)))) /
          (Complex.I * ((t - t₀ : ℝ) : ℂ)) := by
      dsimp only [Sfn, g]
      rw [hshift_sum (n : ℝ) t, Complex.ofReal_natCast]
      have harg : Complex.I * ((t₀ - t : ℝ) : ℂ) = -(Complex.I * ((t - t₀ : ℝ) : ℂ)) := by
        push_cast; ring
      rw [harg, div_neg, sub_eq_add_neg]
      rfl
    rwa [heq]
  have hSfn_cont (n : ℕ) : ContinuousOn (Sfn n) S := by
    refine (continuous_idealSummatory_div_cpow _ (n : ℝ)).continuousOn.add ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · refine (ContinuousOn.congr (f := fun t : ℝ ↦ (1 : ℂ) / (Complex.I * ((t₀ - t : ℝ) : ℂ))) ?_
        fun u hu ↦ ?_)
      · exact continuousOn_const.div
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.sub continuous_id))).continuousOn
          fun u hu ↦ mul_ne_zero Complex.I_ne_zero
            (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hSt₀ (h ▸ hu)))
      · have hu_ne : Complex.I * ((t₀ - u : ℝ) : ℂ) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero
            (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hSt₀ (h ▸ hu)))
        dsimp only [g]
        rw [Nat.cast_zero, Complex.zero_cpow hu_ne, sub_zero]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hnum : Continuous fun t : ℝ ↦ 1 - (n : ℂ) ^ (Complex.I * ((t₀ - t : ℝ) : ℂ)) :=
        continuous_const.sub (continuous_const.cpow
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))
          (fun _ ↦ Or.inl (by simpa using hn_pos)))
      have hden : Continuous fun t : ℝ ↦ Complex.I * ((t₀ - t : ℝ) : ℂ) :=
        continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))
      exact hnum.continuousOn.div hden.continuousOn fun t ht ↦
        mul_ne_zero Complex.I_ne_zero
          (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hSt₀ (h ▸ ht)))
  obtain ⟨x₀, hx₀, habel⟩ := abelSum_invLog_of_tendstoUniformlyOn hSfn_cont hSfn_lim hε
  refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩
  obtain ⟨F, hF_cont, hF_bd, hF_lim⟩ := habel x hx
  have hG_lim := tendstoUniformlyOn_abel_oscillatoryTail t₀ x hS hSt₀
  have htot := hF_lim.add hG_lim
  refine ⟨F, hF_cont, hF_bd, ?_⟩
  refine htot.congr ?_
  filter_upwards [eventually_ge_atTop (oscillatoryCutoff x)] with N hN t _
  set M := oscillatoryCutoff x
  have hM3 : 3 ≤ M := three_le_oscillatoryCutoff x
  change (∑ k ∈ Finset.range (N - M),
        (Sfn (M + k) t - Sfn (M + k - 1) t) / (Real.log ((M + k : ℕ) : ℝ) : ℂ)) +
      (-∑ k ∈ Finset.range (N - M),
        (g (M + k) t - g (M + k - 1) t) / (Real.log ((M + k : ℕ) : ℝ) : ℂ)) =
    partialPrimePowerLogSum w (N : ℝ) (1 + Complex.I * (t : ℂ)) -
      partialPrimePowerLogSum w x (1 + Complex.I * (t : ℂ))
  rw [partialPrimePowerLogSum_sub_eq_sum_range w (hx₀.trans_le hx) hN, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [unitaryEulerLogCoeff_div_cpow_eq_sub w (by omega) (1 + Complex.I * (t : ℂ))]
  dsimp only [Sfn]
  ring

/-! ### 4. Exponential Identification of Ordered Prime-Power Limits with `L_f(1 + it, χ)` -/

/-- **Holomorphic logarithm of `unitaryHeckeLFunction hχ`** on an open neighborhood of
`{s | 1 ≤ s.re}` when `χ` is nontrivial on `C_K¹`, extending `w.1.primePowSum` from
`{s | 1 < s.re}`. -/
theorem exists_differentiableOn_exp_eq_unitaryHeckeLFunction_of_nontrivial
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ))) :
    ∃ (Ω : Set ℂ) (P : ℂ → ℂ), IsOpen Ω ∧ {s : ℂ | 1 ≤ s.re} ⊆ Ω ∧
      DifferentiableOn ℂ P Ω ∧
      (∀ s ∈ Ω, Complex.exp (P s) = unitaryHeckeLFunction hχ s) ∧
      (∀ s : ℂ, 1 < s.re →
        LSeriesHasSum (unitaryEulerLogCoeff (unitaryHeckeWeight χ hχ)) s (P s)) := by
  set w := unitaryHeckeWeight χ hχ
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcovU : {s : ℂ | 1 ≤ s.re} ⊆ {s : ℂ | 0 < s.re} :=
    fun _ (hs : 1 ≤ _) ↦ zero_lt_one.trans_le hs
  obtain ⟨Ω, hΩ, hcov, P, hPd, hPexp, hPf⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp_le_re hU hcovU
      (analyticOnNhd_unitaryHeckeLFunction_of_nontrivial hχ hnt).differentiableOn
      (fun _ hs ↦ unitaryHeckeLFunction_ne_zero_of_nontrivial hχ hnt hs)
      (differentiableOn_primePowSum w)
      fun s hs ↦ by
        change Complex.exp (w.1.primePowSum s) = unitaryHeckeLFunction hχ s
        rw [exp_primePowSum_eq_LSeries w hs,
          ← eqOn_unitaryHeckeLFunction_LSeries_of_nontrivial hχ hnt hs]
  refine ⟨Ω, P, hΩ, hcov, hPd, fun s hs ↦ hPexp hs, fun s hs ↦ ?_⟩
  rw [hPf hs]
  exact LSeriesHasSum_unitaryEulerLogCoeff w hs

/-- **Uniform convergence of `partialPrimePowerLogSum` to a continuous logarithm of `L_f` on
`1 + I * S`** when `χ` is nontrivial on `C_K¹`. -/
theorem tendstoUniformlyOn_partialPrimePowerLogSum_of_nontrivial
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * (t : ℂ)))
    {S : Set ℝ} (hS : IsCompact S) :
    ∃ P : ℂ → ℂ, ContinuousOn P {s : ℂ | 1 ≤ s.re} ∧
      (∀ s : ℂ, 1 ≤ s.re → Complex.exp (P s) = unitaryHeckeLFunction hχ s) ∧
      TendstoUniformlyOn
        (fun (x : ℝ) (t : ℝ) ↦
          partialPrimePowerLogSum (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)))
        (fun t : ℝ ↦ P (1 + Complex.I * (t : ℂ))) atTop S := by
  set w := unitaryHeckeWeight χ hχ
  obtain ⟨Ω, P, hΩ, hcov, hPd, hPexp, hPser⟩ :=
    exists_differentiableOn_exp_eq_unitaryHeckeLFunction_of_nontrivial hχ hnt
  have hunif_nat := tendstoUniformlyOn_boundedDirichlet_ordered_one_add_mul_I
    (a := unitaryEulerLogCoeff w) (M := (Module.finrank ℚ K : ℝ))
    (fun n _ ↦ norm_unitaryEulerLogCoeff_le w n) hΩ hcov hPd hPser hS
  refine ⟨P, hPd.continuousOn.mono hcov, fun s hs ↦ hPexp s (hcov hs), ?_⟩
  have hceil_sub : Tendsto (fun x : ℝ ↦ ⌈x⌉₊ - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨((b + 1 : ℕ) : ℝ), fun x hx ↦ ?_⟩
    have hle : b + 1 ≤ ⌈x⌉₊ := by
      exact_mod_cast hx.trans (Nat.le_ceil x)
    omega
  have hnat_to_real : TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦
        ∑ n ∈ Finset.Icc 1 (⌈x⌉₊ - 1),
          unitaryEulerLogCoeff w n / (n : ℂ) ^ (1 + Complex.I * (t : ℂ)))
      (fun t : ℝ ↦ P (1 + Complex.I * (t : ℂ))) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif_nat ⊢
    intro ε hε
    exact hceil_sub.eventually (hunif_nat ε hε)
  refine hnat_to_real.congr ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx t _
  exact (partialPrimePowerLogSum_eq_sum_Icc w hx (1 + Complex.I * (t : ℂ))).symm

/-- **Abelian exponential identification at a single point `1 + i t` on the 1-line**:
if `w` is a unitary ideal weight, `L` agrees with
`LSeries (normCoeff K w.toIdealArithmeticFunction)` on `1 < s.re` and is continuous at `1 + I * t`,
and the ordered partial sums `∑_{1 ≤ n ≤ N} unitaryEulerLogCoeff w n / n^{1 + I * t}` converge to
`P`, then `exp P = L (1 + I * t)`. -/
theorem exp_eq_of_tendsto_sum_Icc_unitaryEulerLogCoeff
    (w : UnitaryIdealWeight K) {L : ℂ → ℂ} {t : ℝ} {P : ℂ}
    (hL_eq : Set.EqOn L (LSeries (normCoeff K w.toIdealArithmeticFunction)) {s : ℂ | 1 < s.re})
    (hL_cont : ContinuousAt L (1 + Complex.I * (t : ℂ)))
    (hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        unitaryEulerLogCoeff w n / (n : ℂ) ^ (1 + Complex.I * (t : ℂ))) atTop (𝓝 P)) :
    Complex.exp P = L (1 + Complex.I * (t : ℂ)) := by
  let a : ℕ → ℂ := fun n ↦ unitaryEulerLogCoeff w n / (n : ℂ) ^ (Complex.I * (t : ℂ))
  have ha_lim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ)) atTop (𝓝 P) := by
    refine hlim.congr fun N ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    dsimp only [a]
    rw [div_div, mul_comm ((n : ℂ) ^ (Complex.I * (t : ℂ))),
      Complex.cpow_add _ _ hn0, Complex.cpow_one]
  have ha_sum (σ : ℝ) (hσ : 1 < σ) : LSeriesSummable a (σ : ℂ) := by
    have h1 := (LSeriesHasSum_unitaryEulerLogCoeff w (s := (σ : ℂ) + Complex.I * (t : ℂ))
      (by simpa using hσ)).LSeriesSummable
    refine h1.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [_root_.LSeries.term_of_ne_zero hn, _root_.LSeries.term_of_ne_zero hn]
      dsimp only [a]
      rw [div_div, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), mul_comm]
  have hab := tendsto_LSeries_nhdsGT_one ha_lim ha_sum
  have hexp_lim : Tendsto (fun σ : ℝ ↦ Complex.exp (LSeries a (σ : ℂ))) (𝓝[>] 1)
      (𝓝 (Complex.exp P)) :=
    (Complex.continuous_exp.tendsto P).comp hab
  have hL_lim : Tendsto (fun σ : ℝ ↦ L ((σ : ℂ) + Complex.I * (t : ℂ))) (𝓝[>] 1)
      (𝓝 (L (1 + Complex.I * (t : ℂ)))) := by
    have hcont : ContinuousAt (fun σ : ℝ ↦ (σ : ℂ) + Complex.I * (t : ℂ)) 1 :=
      (Complex.continuous_ofReal.add continuous_const).continuousAt
    have h1 : ((1 : ℝ) : ℂ) + Complex.I * (t : ℂ) = 1 + Complex.I * (t : ℂ) := by simp
    exact (hL_cont.tendsto.comp (h1 ▸ hcont.tendsto)).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hexp_lim (hL_lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  have hser_eq : LSeries a (σ : ℂ) = w.1.primePowSum ((σ : ℂ) + Complex.I * (t : ℂ)) := by
    have hhs := LSeriesHasSum_unitaryEulerLogCoeff w (s := (σ : ℂ) + Complex.I * (t : ℂ))
      (by simpa using hσ)
    rw [← hhs.LSeries_eq]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [_root_.LSeries.term_of_ne_zero hn, _root_.LSeries.term_of_ne_zero hn]
      dsimp only [a]
      rw [div_div, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), mul_comm]
  rw [hser_eq, exp_primePowSum_eq_LSeries w (by simpa using hσ),
    ← hL_eq (by simpa using hσ)]

/-- Continuity in `t : ℝ` of `partialPrimePowerLogSum w x (1 + I * t)`. -/
theorem continuous_partialPrimePowerLogSum_one_add_mul_I (w : UnitaryIdealWeight K) (x : ℝ) :
    Continuous fun t : ℝ ↦ partialPrimePowerLogSum w x (1 + Complex.I * (t : ℂ)) := by
  simp_rw [partialPrimePowerLogSum_def]
  refine Finset.induction_on (primePowersLT K x) continuous_const fun A T hA ih ↦ ?_
  simp_rw [Finset.sum_insert hA]
  have hpos : (0 : ℝ) < Ideal.absNorm (A : Ideal (𝓞 K)) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      ((Ideal.absNorm_eq_zero_iff (I := (A : Ideal (𝓞 K)))).not.mpr
        (nonZeroDivisors.coe_ne_zero A.1)))
  have hcpow : Continuous fun t : ℝ ↦
      (Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ)) :=
    continuous_const.cpow (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
      (fun _ ↦ Or.inl (by simpa using hpos))
  have hne : ∀ t : ℝ,
      (primePowerExponent A : ℂ) *
        (Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ (1 + Complex.I * (t : ℂ)) ≠ 0 :=
    fun t ↦ mul_ne_zero (Nat.cast_ne_zero.mpr (primePowerExponent_pos A).ne')
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne')))
  exact (continuous_const.div (continuous_const.mul hcpow) hne).add ih

/-- **Uniform convergence of `partialPrimePowerLogSum` to a continuous logarithm of `L_f` on
compact `S ⊆ ℝ \ {t₀}`** when `χ = |·|^{-i t₀}`:
there exists a continuous function `P : ℝ → ℂ` on `S` such that
- `exp (P t) = unitaryHeckeLFunction hχ (1 + I * t)` for all `t ∈ S`, and
- `partialPrimePowerLogSum (unitaryHeckeWeight χ hχ) x (1 + I * t) → P t` uniformly on `S`
  as `x → ∞`. -/
theorem tendstoUniformlyOn_partialPrimePowerLogSum_of_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {t₀ : ℝ} (ht₀ : χ = HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))))
    {S : Set ℝ} (hS : IsCompact S) (hSt₀ : t₀ ∉ S) :
    ∃ P : ℝ → ℂ, ContinuousOn P S ∧
      (∀ t ∈ S, Complex.exp (P t) = unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ))) ∧
      TendstoUniformlyOn
        (fun (x : ℝ) (t : ℝ) ↦
          partialPrimePowerLogSum (unitaryHeckeWeight χ hχ) x (1 + Complex.I * (t : ℂ)))
        P atTop S := by
  set w := unitaryHeckeWeight χ hχ
  obtain ⟨x₁, hx₁, htail₁⟩ := exists_tail_partialPrimePowerLogSum_of_normPow hχ ht₀ hS hSt₀ one_pos
  obtain ⟨F₁, hF₁_cont, -, hF₁_lim⟩ := htail₁ x₁ le_rfl
  let P : ℝ → ℂ := fun t ↦
    partialPrimePowerLogSum w x₁ (1 + Complex.I * (t : ℂ)) + F₁ t + oscillatoryTail t₀ x₁ t
  have hP_cont : ContinuousOn P S :=
    ((continuous_partialPrimePowerLogSum_one_add_mul_I w x₁).continuousOn.add hF₁_cont).add
      ((continuousOn_oscillatoryTail t₀ x₁).mono fun t ht h ↦ hSt₀ (h ▸ ht))
  have hP_nat : TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦ partialPrimePowerLogSum w (N : ℝ) (1 + Complex.I * (t : ℂ)))
      P atTop S := by
    have hconst : TendstoUniformlyOn
        (fun (_ : ℕ) (t : ℝ) ↦ partialPrimePowerLogSum w x₁ (1 + Complex.I * (t : ℂ)))
        (fun t : ℝ ↦ partialPrimePowerLogSum w x₁ (1 + Complex.I * (t : ℂ))) atTop S :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa
    refine ((hconst.add hF₁_lim).congr_right fun t _ ↦ by
      change partialPrimePowerLogSum w x₁ (1 + Complex.I * (t : ℂ)) +
          (F₁ t + oscillatoryTail t₀ x₁ t) = P t
      dsimp only [P]; ring).congr ?_
    exact Eventually.of_forall fun N t _ ↦ by
      change partialPrimePowerLogSum w x₁ (1 + Complex.I * (t : ℂ)) +
          (partialPrimePowerLogSum w (N : ℝ) (1 + Complex.I * (t : ℂ)) -
            partialPrimePowerLogSum w x₁ (1 + Complex.I * (t : ℂ))) =
        partialPrimePowerLogSum w (N : ℝ) (1 + Complex.I * (t : ℂ))
      ring
  have hP_real : TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦ partialPrimePowerLogSum w x (1 + Complex.I * (t : ℂ)))
      P atTop S := by
    have hceil : Tendsto (fun x : ℝ ↦ ⌈x⌉₊) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨(b : ℝ), fun x hx ↦ by exact_mod_cast hx.trans (Nat.le_ceil x)⟩
    have h1 : TendstoUniformlyOn
        (fun (x : ℝ) (t : ℝ) ↦ partialPrimePowerLogSum w (⌈x⌉₊ : ℝ) (1 + Complex.I * (t : ℂ)))
        P atTop S := by
      rw [Metric.tendstoUniformlyOn_iff] at hP_nat ⊢
      intro ε hε
      exact hceil.eventually (hP_nat ε hε)
    refine h1.congr ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx t _
    change partialPrimePowerLogSum w (⌈x⌉₊ : ℝ) (1 + Complex.I * (t : ℂ)) =
      partialPrimePowerLogSum w x (1 + Complex.I * (t : ℂ))
    have hceil_gt : (1 : ℝ) < (⌈x⌉₊ : ℝ) := by
      have : 1 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa using hx)
      exact_mod_cast this
    rw [partialPrimePowerLogSum_eq_sum_Icc w hceil_gt, Nat.ceil_natCast,
      partialPrimePowerLogSum_eq_sum_Icc w hx]
  have hP_exp : ∀ t ∈ S,
      Complex.exp (P t) = unitaryHeckeLFunction hχ (1 + Complex.I * (t : ℂ)) := by
    intro t ht
    have hne : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 1 + Complex.I * (t₀ : ℂ) := by
      intro h
      have him : t = t₀ := by
        simpa using congrArg Complex.im h
      exact hSt₀ (him ▸ ht)
    have hdiff := (differentiableOn_and_ne_zero_unitaryHeckeLFunction_of_normPow hχ ht₀).1
    have hopen : IsOpen
        ({s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} \ {1 + Complex.I * (t₀ : ℂ)}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    have hmem : (1 : ℂ) + Complex.I * (t : ℂ) ∈
        {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} \ {1 + Complex.I * (t₀ : ℂ)} := by
      refine ⟨setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K (by simp), hne⟩
    have hcont : ContinuousAt (unitaryHeckeLFunction hχ) (1 + Complex.I * (t : ℂ)) :=
      (hdiff.differentiableAt (hopen.mem_nhds hmem)).continuousAt
    have hlim_t : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        unitaryEulerLogCoeff w n / (n : ℂ) ^ (1 + Complex.I * (t : ℂ))) atTop (𝓝 (P t)) := by
      have hpt := (hP_nat.tendsto_at ht).comp (tendsto_add_atTop_nat 1)
      refine hpt.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hgt : (1 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < N + 1)
      simp only [Function.comp_apply]
      rw [partialPrimePowerLogSum_eq_sum_Icc w hgt, Nat.ceil_natCast, Nat.add_sub_cancel]
    exact exp_eq_of_tendsto_sum_Icc_unitaryEulerLogCoeff w
      (eqOn_unitaryHeckeLFunction_LSeries_of_normPow hχ ht₀) hcont hlim_t
  exact ⟨P, hP_cont, hP_exp, hP_real⟩

end TauCeti.LFunctions
