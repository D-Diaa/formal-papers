/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import PaperLib.Analysis.LaplaceTransform.ExponentialSeries.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.LaplaceTransform.ExponentialSeries.Uniqueness
import PaperLib.Analysis.LaplaceTransform.SupportTheorem
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Half-Plane Analyticity and Laplace-Asymptotic Uniqueness for Spectral Resolvent Series

This module extends `PaperLib.Analysis.LaplaceTransform.ExponentialSeries` with complex
analyticity, Laplace integral identities, and spectral fiber uniqueness theorems on the canonical
open right half-plane `Complex.openRightHalfPlane` (`{s : ℂ | 0 < s.re}`):

1. **Complex Dirichlet series zero-accumulation uniqueness**:
   `LaplaceTransform.complexDirichletSeries`, its bridge to `expLinearSeries γ τ 0`, the
   half-plane norm bound `LaplaceTransform.norm_complexDirichletSeries_le`, right-half-plane
   analyticity `LaplaceTransform.analyticOnNhd_complexDirichletSeries`, zero-accumulation uniqueness
   `LaplaceTransform.complexDirichletSeries_eq_zero_of_accPt_zeros`, the Two-Spectrum Relaxation
   Comparison Principle
   (`LaplaceTransform.principal_fiber_sum_eq_zero_of_two_relaxation_series_eqOn_Ioo` and
   `LaplaceTransform.principal_fiber_sum_eq_zero_of_two_relaxation_series_eqOn_Ioo_real`), and
   sharpness counterexamples for equal exponents and isolated zeros.
2. **Spectral resolvent series and Laplace convolution identities**:
   `LaplaceTransform.spectralResolventSeries`, analyticity on the resolvent complement
   `{s : ℂ | ∀ n, s + (γ n : ℂ) ≠ 0}`
   (`LaplaceTransform.analyticOnNhd_spectralResolventSeries`) and on `Complex.openRightHalfPlane`,
   the uniform norm bound `LaplaceTransform.norm_spectralResolventSeries_le`, right-half-plane
   analyticity of multi-window series
   `LaplaceTransform.analyticOnNhd_windowedSpectralResolventSeries`, and the unilateral Laplace
   identities `LaplaceTransform.integral_cexp_neg_mul_tsum_one_sub_cexp_eq` and
   `LaplaceTransform.integral_cexp_neg_mul_window_conv_eq`.
3. **Exponential Laplace-asymptotic fiber uniqueness**:
   `LaplaceTransform.fiber_sum_eq_zero_of_cexp_mul_spectralResolventSeries_tendsto_zero` and its
   `Filter.comap Complex.re atTop` wrapper, proved via the Arendt–Batty–Hieber–Neubrander Müntz
   support theorem (`MeasureTheory.ae_eq_zero_Ioo_of_laplace_exp_bound_muntz`) and
   `IsHalfPlaneSummable.left_fiber_sum_eq_zero_of_tendsto_atTop_of_eqOn_Ioo`, together with the
   `ε = 0` sharpness witness
   `LaplaceTransform.exists_spectralResolventSeries_eps_zero_tendsto_zero_fiber_ne_zero`.

## Main declarations

- `LaplaceTransform.complexDirichletSeries`, `LaplaceTransform.complexDirichletSeries_def`,
  `LaplaceTransform.complexDirichletSeries_apply`,
  `LaplaceTransform.complexDirichletSeries_zero_right`,
  `LaplaceTransform.complexDirichletSeries_eq_expLinearSeries`,
  `LaplaceTransform.isHalfPlaneSummable_of_nonneg_of_summable_norm`,
  `LaplaceTransform.summable_complexDirichletSeries_term`,
  `LaplaceTransform.norm_complexDirichletSeries_le`,
  `LaplaceTransform.analyticOnNhd_complexDirichletSeries`,
  `LaplaceTransform.complexDirichletSeries_eq_zero_of_accPt_zeros`
- `LaplaceTransform.principal_fiber_sum_eq_zero_of_two_relaxation_series_eqOn_Ioo`,
  `LaplaceTransform.principal_fiber_sum_eq_zero_of_two_relaxation_series_eqOn_Ioo_real`,
  `LaplaceTransform.exists_complexDirichletSeries_eqOn_zero_ne_zero_of_non_strictMono`,
  `LaplaceTransform.complexDirichletSeries_one_sub_two_exp_zeros_witness`
- `LaplaceTransform.spectralResolventSeries`, `LaplaceTransform.spectralResolventSeries_def`,
  `LaplaceTransform.spectralResolventSeries_apply`,
  `LaplaceTransform.spectralResolventSeries_zero_right`,
  `LaplaceTransform.isOpen_resolventComplement`,
  `LaplaceTransform.analyticOnNhd_spectralResolventSeries`,
  `LaplaceTransform.analyticOnNhd_spectralResolventSeries_openRightHalfPlane`,
  `LaplaceTransform.norm_spectralResolventSeries_le`,
  `LaplaceTransform.analyticOnNhd_windowedSpectralResolventSeries`
- `LaplaceTransform.integral_cexp_neg_mul_tsum_one_sub_cexp_eq`,
  `LaplaceTransform.integral_cexp_neg_mul_window_conv_eq`
- `LaplaceTransform.fiber_sum_eq_zero_of_cexp_mul_spectralResolventSeries_tendsto_zero`,
  `LaplaceTransform.fiber_sum_eq_zero_of_cexp_mul_spectralResolventSeries_tendsto_comap_re`,
  `LaplaceTransform.exists_spectralResolventSeries_eps_zero_tendsto_zero_fiber_ne_zero`
-/

public section

noncomputable section

namespace LaplaceTransform

section OpenRightHalfPlaneAndDirichlet

open Filter MeasureTheory Metric Set Topology

private lemma isPreconnected_complexOpenRightHalfPlane :
    IsPreconnected Complex.openRightHalfPlane := by
  rw [Complex.openRightHalfPlane_def]
  exact (convex_halfSpace_re_gt 0).isPreconnected

/-- The complex Dirichlet series `∑' n, τ n * exp (-γ n * s)`. -/
@[expose] def complexDirichletSeries (γ : ℕ → ℝ) (τ : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, τ n * Complex.exp (-(γ n : ℂ) * s)

/-- Function-level unfolding of `complexDirichletSeries`. -/
lemma complexDirichletSeries_def (γ : ℕ → ℝ) (τ : ℕ → ℂ) :
    complexDirichletSeries γ τ = fun s ↦ ∑' n : ℕ, τ n * Complex.exp (-(γ n : ℂ) * s) :=
  rfl

/-- Pointwise unfolding of `complexDirichletSeries`. -/
@[simp, grind =]
lemma complexDirichletSeries_apply (γ : ℕ → ℝ) (τ : ℕ → ℂ) (s : ℂ) :
    complexDirichletSeries γ τ s = ∑' n : ℕ, τ n * Complex.exp (-(γ n : ℂ) * s) :=
  rfl

/-- `complexDirichletSeries` vanishes for zero coefficients. -/
lemma complexDirichletSeries_zero_right (γ : ℕ → ℝ) (s : ℂ) :
    complexDirichletSeries γ 0 s = 0 := by
  simp only [complexDirichletSeries_apply, Pi.zero_apply, zero_mul, tsum_zero]

/-- `complexDirichletSeries γ τ` coincides with `expLinearSeries γ τ 0`. -/
lemma complexDirichletSeries_eq_expLinearSeries (γ : ℕ → ℝ) (τ : ℕ → ℂ) (s : ℂ) :
    complexDirichletSeries γ τ s = expLinearSeries γ τ 0 s := by
  simp only [complexDirichletSeries_apply, expLinearSeries_apply, expLinearSeriesTerm_apply,
    Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, mul_comm]

/-- Nonnegative exponents `γ` and `ℓ¹`-summable coefficients `τ` yield
`IsHalfPlaneSummable γ τ 0`. -/
lemma isHalfPlaneSummable_of_nonneg_of_summable_norm {E : Type*} [SeminormedAddCommGroup E]
    {γ : ℕ → ℝ} {τ : ℕ → E} (hγ : ∀ n, 0 ≤ γ n) (hτ : Summable (fun n ↦ ‖τ n‖)) :
    IsHalfPlaneSummable γ τ 0 := by
  rw [isHalfPlaneSummable_iff]
  intro δ hδ
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hτ
  simp only [Pi.zero_apply, norm_zero, add_zero]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (hγ n)))

/-- Termwise summability of `complexDirichletSeries γ τ s` for `0 ≤ s.re` when `0 ≤ γ n` and
`∑ ‖τ n‖ < ∞`. -/
theorem summable_complexDirichletSeries_term {γ : ℕ → ℝ} {τ : ℕ → ℂ}
    (hγ : ∀ n, 0 ≤ γ n) (hτ : Summable (fun n ↦ ‖τ n‖)) {s : ℂ} (hs : 0 ≤ s.re) :
    Summable (fun n : ℕ ↦ τ n * Complex.exp (-(γ n : ℂ) * s)) := by
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hτ).of_norm
  rw [norm_mul, Complex.norm_exp, show (-(γ n : ℂ) * s).re = -γ n * s.re by simp]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγ n)) hs))

/-- Uniform norm bound `‖complexDirichletSeries γ τ s‖ ≤ ∑' n, ‖τ n‖` on `{s : ℂ | 0 ≤ s.re}`. -/
theorem norm_complexDirichletSeries_le {γ : ℕ → ℝ} {τ : ℕ → ℂ}
    (hγ : ∀ n, 0 ≤ γ n) (hτ : Summable (fun n ↦ ‖τ n‖)) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖complexDirichletSeries γ τ s‖ ≤ ∑' n : ℕ, ‖τ n‖ := by
  have hnorm : Summable (fun n : ℕ ↦ ‖τ n * Complex.exp (-(γ n : ℂ) * s)‖) :=
    (summable_complexDirichletSeries_term hγ hτ hs).norm
  refine (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun n ↦ ?_) hτ)
  rw [norm_mul, Complex.norm_exp, show (-(γ n : ℂ) * s).re = -γ n * s.re by simp]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγ n)) hs))

/-- Complex analyticity of `complexDirichletSeries γ τ` on `Complex.openRightHalfPlane` when
`0 ≤ γ n`
and `∑ ‖τ n‖ < ∞`. -/
theorem analyticOnNhd_complexDirichletSeries {γ : ℕ → ℝ} {τ : ℕ → ℂ}
    (hγ : ∀ n, 0 ≤ γ n) (hτ : Summable (fun n ↦ ‖τ n‖)) :
    AnalyticOnNhd ℂ (complexDirichletSeries γ τ) Complex.openRightHalfPlane := by
  have hhp : IsHalfPlaneSummable γ τ 0 := isHalfPlaneSummable_of_nonneg_of_summable_norm hγ hτ
  have heq : complexDirichletSeries γ τ = expLinearSeries γ τ 0 :=
    funext (complexDirichletSeries_eq_expLinearSeries γ τ)
  rw [heq, Complex.openRightHalfPlane_def]
  exact hhp.analyticOnNhd_expLinearSeries

/-- Zero-accumulation uniqueness on `Complex.openRightHalfPlane`: if `0 ≤ γ 0`, `StrictMono γ`,
`Summable (fun n ↦ ‖τ n‖)`, and the zero set of `complexDirichletSeries γ τ` inside
`Complex.openRightHalfPlane` accumulates at `s₀ ∈ Complex.openRightHalfPlane`, then `τ n = 0` for
all `n`. -/
theorem complexDirichletSeries_eq_zero_of_accPt_zeros {γ : ℕ → ℝ} {τ : ℕ → ℂ}
    (hγ0 : 0 ≤ γ 0) (hγ : StrictMono γ) (hτ : Summable (fun n ↦ ‖τ n‖))
    {s₀ : ℂ} (hs₀ : s₀ ∈ Complex.openRightHalfPlane)
    (hacc : AccPt s₀
      (Filter.principal {s ∈ Complex.openRightHalfPlane | complexDirichletSeries γ τ s = 0}))
    (n : ℕ) :
    τ n = 0 := by
  have hγ_nn : ∀ k, 0 ≤ γ k := fun k ↦ hγ0.trans (hγ.monotone (Nat.zero_le k))
  have han : AnalyticOnNhd ℂ (complexDirichletSeries γ τ) Complex.openRightHalfPlane :=
    analyticOnNhd_complexDirichletSeries hγ_nn hτ
  have hfreq : ∃ᶠ s in 𝓝[≠] s₀, complexDirichletSeries γ τ s = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono fun _ hs ↦ hs.2
  have hzero_rhp : EqOn (complexDirichletSeries γ τ) 0 Complex.openRightHalfPlane :=
    han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_complexOpenRightHalfPlane hs₀ hfreq
  have hhp : IsHalfPlaneSummable γ τ 0 := isHalfPlaneSummable_of_nonneg_of_summable_norm hγ_nn hτ
  refine hhp.left_eq_zero_of_strictMono_of_eqOn_Ioo hγ le_rfl zero_lt_one (fun t ht ↦ ?_) n
  have ht_rhp : (t : ℂ) ∈ Complex.openRightHalfPlane := by
    simpa only [Complex.mem_openRightHalfPlane_iff, Complex.ofReal_re] using ht.1
  have ht_eq := hzero_rhp ht_rhp
  rwa [Pi.zero_apply, complexDirichletSeries_eq_expLinearSeries, expLinearSeries_ofReal] at ht_eq

private def interleaveSeq {E : Type*} (x₀ : E) (f₁ f₂ : ℕ → E) : ℕ → E
  | 0 => x₀
  | k + 1 => if k % 2 = 0 then f₁ (k / 2) else f₂ (k / 2)

private lemma interleaveSeq_zero {E : Type*} (x₀ : E) (f₁ f₂ : ℕ → E) :
    interleaveSeq x₀ f₁ f₂ 0 = x₀ := rfl

private lemma interleaveSeq_two_mul_add_one {E : Type*} (x₀ : E) (f₁ f₂ : ℕ → E) (n : ℕ) :
    interleaveSeq x₀ f₁ f₂ (2 * n + 1) = f₁ n := by
  simp [interleaveSeq, Nat.mul_div_right n two_pos]

private lemma interleaveSeq_two_mul_add_two {E : Type*} (x₀ : E) (f₁ f₂ : ℕ → E) (n : ℕ) :
    interleaveSeq x₀ f₁ f₂ (2 * n + 2) = f₂ n := by
  have heq : 2 * n + 2 = (2 * n + 1) + 1 := by omega
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [heq]
  simp [interleaveSeq, hmod, hdiv]

private lemma tendsto_interleaveSeq_atTop {γ₁ γ₂ : ℕ → ℝ}
    (hγ₁ : Tendsto γ₁ atTop atTop) (hγ₂ : Tendsto γ₂ atTop atTop) :
    Tendsto (interleaveSeq 0 γ₁ γ₂) atTop atTop := by
  rw [tendsto_atTop_atTop] at hγ₁ hγ₂ ⊢
  intro B
  obtain ⟨N₁, hN₁⟩ := hγ₁ B
  obtain ⟨N₂, hN₂⟩ := hγ₂ B
  refine ⟨2 * max N₁ N₂ + 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : max N₁ N₂ ≤ m / 2 := by omega
  dsimp only [interleaveSeq]
  split_ifs
  · exact hN₁ (m / 2) ((le_max_left N₁ N₂).trans hm)
  · exact hN₂ (m / 2) ((le_max_right N₁ N₂).trans hm)

private lemma summable_norm_interleaveSeq {E : Type*} [NormedAddCommGroup E]
    {x₀ : E} {f₁ f₂ : ℕ → E}
    (hf₁ : Summable (fun n ↦ ‖f₁ n‖)) (hf₂ : Summable (fun n ↦ ‖f₂ n‖)) :
    Summable (fun k ↦ ‖interleaveSeq x₀ f₁ f₂ k‖) := by
  refine (summable_nat_add_iff 1).mp
    (Summable.even_add_odd (f := fun k ↦ ‖interleaveSeq x₀ f₁ f₂ (k + 1)‖) ?_ ?_)
  · simpa [interleaveSeq_two_mul_add_one] using hf₁
  · simpa [show ∀ n, interleaveSeq x₀ f₁ f₂ (2 * n + 1 + 1) = f₂ n from fun n ↦
      interleaveSeq_two_mul_add_two x₀ f₁ f₂ n] using hf₂

private lemma summable_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {γ : ℕ → ℝ} {a : ℕ → E} (hγ : ∀ n, 0 ≤ γ n)
    (ha : Summable (fun n ↦ ‖a n‖)) {s : ℝ} (hs : 0 ≤ s) :
    Summable (fun n : ℕ ↦ Real.exp (-γ n * s) • a n) := by
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ha).of_norm
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγ n)) hs))

private lemma principal_fiber_sum_eq_zero_of_two_relaxation_series_eqOn_Ioo_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {γ₁ γ₂ : ℕ → ℝ} (hγ₁_pos : ∀ n, 0 < γ₁ n) (hγ₂_pos : ∀ n, 0 < γ₂ n)
    (hγ₁_top : Tendsto γ₁ atTop atTop) (hγ₂_top : Tendsto γ₂ atTop atTop)
    {a₁ a₂ : ℕ → E} (ha₁ : Summable (fun n ↦ ‖a₁ n‖)) (ha₂ : Summable (fun n ↦ ‖a₂ n‖))
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (heq : ∀ t ∈ Set.Ioo t₀ t₁,
      (∑' n : ℕ, (1 - Real.exp (-γ₁ n * (t - t₀))) • a₁ n) =
        ∑' n : ℕ, (1 - Real.exp (-γ₂ n * (t - t₀))) • a₂ n)
    {μ₀ : ℝ} (hμ₁ : ∀ n, μ₀ ≤ γ₁ n) (hμ₂ : ∀ n, μ₀ < γ₂ n)
    (F : Finset ℕ) (hF : ∀ n, n ∈ F ↔ γ₁ n = μ₀) :
    ∑ n ∈ F, a₁ n = 0 := by
  by_cases hF_empty : F = ∅
  · simp [hF_empty]
  obtain ⟨n₀, hn₀⟩ := Finset.nonempty_iff_ne_empty.mpr hF_empty
  have hμ₀_pos : 0 < μ₀ := by rw [← (hF n₀).mp hn₀]; exact hγ₁_pos n₀
  let γ : ℕ → ℝ := interleaveSeq 0 γ₁ γ₂
  let c : ℕ → E := interleaveSeq ((∑' n, a₁ n) - ∑' n, a₂ n) (fun n ↦ -a₁ n) a₂
  have hγ_nn : ∀ k, 0 ≤ γ k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ m =>
      dsimp only [γ, interleaveSeq]
      split_ifs
      · exact (hγ₁_pos _).le
      · exact (hγ₂_pos _).le
  have hc_norm : Summable (fun k ↦ ‖c k‖) :=
    summable_norm_interleaveSeq (by simpa only [norm_neg] using ha₁) ha₂
  have hhp : IsHalfPlaneSummable γ c 0 :=
    isHalfPlaneSummable_of_nonneg_of_summable_norm hγ_nn hc_norm
  have hγ_top : Tendsto γ atTop atTop := tendsto_interleaveSeq_atTop hγ₁_top hγ₂_top
  have hzero : ∀ s ∈ Set.Ioo 0 (t₁ - t₀), realExpLinearSeries γ c 0 s = 0 := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    have heq_s := heq (s + t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [add_sub_cancel_right] at heq_s
    have hsumm₁ := summable_exp_neg_smul (fun n ↦ (hγ₁_pos n).le) ha₁ hs_pos.le
    have hsumm₂ := summable_exp_neg_smul (fun n ↦ (hγ₂_pos n).le) ha₂ hs_pos.le
    have hsub₁ : (∑' n, (1 - Real.exp (-γ₁ n * s)) • a₁ n) =
        (∑' n, a₁ n) - ∑' n, Real.exp (-γ₁ n * s) • a₁ n := by
      simp_rw [sub_smul, one_smul]; exact ha₁.of_norm.tsum_sub hsumm₁
    have hsub₂ : (∑' n, (1 - Real.exp (-γ₂ n * s)) • a₂ n) =
        (∑' n, a₂ n) - ∑' n, Real.exp (-γ₂ n * s) • a₂ n := by
      simp_rw [sub_smul, one_smul]; exact ha₂.of_norm.tsum_sub hsumm₂
    rw [hsub₁, hsub₂] at heq_s
    have hsumm_term := hhp.summable_realExpLinearSeriesTerm hs_pos
    have hsplit0 : realExpLinearSeries γ c 0 s =
        realExpLinearSeriesTerm γ c 0 0 s + ∑' k, realExpLinearSeriesTerm γ c 0 (k + 1) s := by
      rw [realExpLinearSeries_apply]
      exact tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hsumm_term)
    have h0_term : realExpLinearSeriesTerm γ c 0 0 s = (∑' n, a₁ n) - ∑' n, a₂ n := by
      simp [realExpLinearSeriesTerm_apply, γ, c, interleaveSeq_zero]
    have heven : Summable (fun n ↦ realExpLinearSeriesTerm γ c 0 (2 * n + 1) s) := by
      refine hsumm₁.neg.congr fun n ↦ ?_
      simp [realExpLinearSeriesTerm_apply, γ, c, interleaveSeq_two_mul_add_one]
    have hodd : Summable (fun n ↦ realExpLinearSeriesTerm γ c 0 (2 * n + 1 + 1) s) := by
      refine hsumm₂.congr fun n ↦ ?_
      simp [realExpLinearSeriesTerm_apply, γ, c, show 2 * n + 1 + 1 = 2 * n + 2 from rfl,
        interleaveSeq_two_mul_add_two]
    have hsplit1 : (∑' k, realExpLinearSeriesTerm γ c 0 (k + 1) s) =
        (∑' n, realExpLinearSeriesTerm γ c 0 (2 * n + 1) s) +
          ∑' n, realExpLinearSeriesTerm γ c 0 (2 * n + 1 + 1) s :=
      (tsum_even_add_odd (f := fun k ↦ realExpLinearSeriesTerm γ c 0 (k + 1) s) heven hodd).symm
    have hsum_even : (∑' n, realExpLinearSeriesTerm γ c 0 (2 * n + 1) s) =
        -(∑' n, Real.exp (-γ₁ n * s) • a₁ n) := by
      rw [← tsum_neg]
      refine tsum_congr fun n ↦ ?_
      simp [realExpLinearSeriesTerm_apply, γ, c, interleaveSeq_two_mul_add_one]
    have hsum_odd : (∑' n, realExpLinearSeriesTerm γ c 0 (2 * n + 1 + 1) s) =
        ∑' n, Real.exp (-γ₂ n * s) • a₂ n := by
      refine tsum_congr fun n ↦ ?_
      simp [realExpLinearSeriesTerm_apply, γ, c, show 2 * n + 1 + 1 = 2 * n + 2 from rfl,
        interleaveSeq_two_mul_add_two]
    calc
      realExpLinearSeries γ c 0 s
        = ((∑' n, a₁ n) - ∑' n, a₂ n) +
            (-(∑' n, Real.exp (-γ₁ n * s) • a₁ n) + ∑' n, Real.exp (-γ₂ n * s) • a₂ n) := by
          rw [hsplit0, h0_term, hsplit1, hsum_even, hsum_odd]
      _ = ((∑' n, a₁ n) - ∑' n, Real.exp (-γ₁ n * s) • a₁ n) -
            ((∑' n, a₂ n) - ∑' n, Real.exp (-γ₂ n * s) • a₂ n) := by abel
      _ = 0 := sub_eq_zero.mpr heq_s
  let S : Finset ℕ := F.image (fun n ↦ 2 * n + 1)
  have hc0 : c 0 = 0 := by
    have hS0 : ∀ k : ℕ, k ∈ ({0} : Finset ℕ) ↔ γ k = 0 := fun k ↦ by
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; simp [γ, interleaveSeq_zero]
      · intro hgk
        cases k with
        | zero => rfl
        | succ m =>
          dsimp only [γ, interleaveSeq] at hgk
          split_ifs at hgk
          · exact absurd hgk (ne_of_gt (hγ₁_pos _))
          · exact absurd hgk (ne_of_gt (hγ₂_pos _))
    have h0 := hhp.left_fiber_sum_eq_zero_of_tendsto_atTop_of_eqOn_Ioo hγ_top le_rfl
      (sub_pos.mpr ht) hzero 0 {0} hS0
    simpa only [Finset.sum_singleton] using h0
  have hS : ∀ k : ℕ, k ∈ S ↔ k ≠ 0 ∧ γ k = μ₀ := by
    intro k
    simp only [S, Finset.mem_image]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨by omega, by simpa [γ, interleaveSeq_two_mul_add_one] using (hF n).mp hn⟩
    · rintro ⟨hk0, hgk⟩
      rcases Nat.eq_zero_or_pos k with rfl | _
      · exact absurd rfl hk0
      · rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
          have hk2 : k = 2 * n + 2 := by omega
          rw [hk2, show γ (2 * n + 2) = γ₂ n from interleaveSeq_two_mul_add_two _ _ _ n] at hgk
          exact absurd hgk (ne_of_gt (hμ₂ n))
        · rw [hm, show γ (2 * m + 1) = γ₁ m from interleaveSeq_two_mul_add_one _ _ _ m] at hgk
          exact ⟨m, (hF m).mpr hgk, hm.symm⟩
  have hsum_S : ∑ k ∈ S, c k = -(∑ n ∈ F, a₁ n) := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
    simp [c, interleaveSeq_two_mul_add_one, Finset.sum_neg_distrib]
  suffices hS_zero : ∑ k ∈ S, c k = 0 by
    rw [hsum_S, neg_eq_zero] at hS_zero; exact hS_zero
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ ?_
  rw [map_sum]
  let cℓ : ℕ → ℝ := fun k ↦ ℓ (c k)
  have hℓ : IsHalfPlaneSummable γ cℓ 0 := by
    convert hhp.map_continuousLinearMap ℓ using 1
    ext; simp
  have hzero_ℓ : ∀ τ : ℝ, 0 < τ → realExpLinearSeries γ cℓ 0 τ = 0 := fun _ hτ ↦ by
    have h0 := hhp.map_realExpLinearSeries_eq_zero_of_eqOn_Ioo ℓ le_rfl (sub_pos.mpr ht) hzero hτ
    simpa only [show (fun j : ℕ ↦ ℓ ((0 : ℕ → E) j)) = 0 from funext fun _ ↦ map_zero ℓ] using h0
  obtain ⟨δ, hδ, hδ_gap⟩ := exists_spectral_gap_of_tendsto_atTop hγ_top μ₀
  let U : Finset ℕ := insert 0 S
  have h0_notMem : 0 ∉ S := fun h0 ↦ ((hS 0).mp h0).1 rfl
  have hgap : ∀ k ∈ ((U : Set ℕ)ᶜ : Set ℕ), μ₀ + δ ≤ γ k := by
    intro k hk
    have hkU : k ≠ 0 ∧ k ∉ S := by
      simpa only [U, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, not_or] using hk
    refine hδ_gap k ?_
    rcases Nat.eq_zero_or_pos k with rfl | _
    · exact absurd rfl hkU.1
    · rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        have hk2 : k = 2 * n + 2 := by omega
        rw [hk2, show γ (2 * n + 2) = γ₂ n from interleaveSeq_two_mul_add_two _ _ _ n]
        exact hμ₂ n
      · have hn_notF : m ∉ F := fun hmF ↦ hkU.2 (Finset.mem_image.mpr ⟨m, hmF, hm.symm⟩)
        have hne : γ₁ m ≠ μ₀ := fun heq_m ↦ hn_notF ((hF m).mpr heq_m)
        rw [hm, show γ (2 * m + 1) = γ₁ m from interleaveSeq_two_mul_add_one _ _ _ m]
        exact lt_of_le_of_ne (hμ₁ m) hne.symm
  have hR : Tendsto (fun τ : ℝ ↦
      ∑' k : ((U : Set ℕ)ᶜ : Set ℕ), Real.exp ((μ₀ - γ k.1) * τ) * (cℓ k.1 + τ * 0))
      atTop (𝓝 0) :=
    hℓ.tendsto_rescaled_tail_atTop_zero ((U : Set ℕ)ᶜ) hδ hgap
  have hident : ∀ τ : ℝ, 0 < τ → (∑ k ∈ S, cℓ k) + τ * 0 +
      (∑' k : ((U : Set ℕ)ᶜ : Set ℕ), Real.exp ((μ₀ - γ k.1) * τ) * (cℓ k.1 + τ * 0)) = 0 := by
    intro τ hτ
    have hsplit := (hℓ.summable_realExpLinearSeriesTerm hτ).sum_add_tsum_compl (s := U)
    rw [← realExpLinearSeries_apply, hzero_ℓ τ hτ] at hsplit
    have hmul0 : Real.exp (μ₀ * τ) *
        (∑ k ∈ U, realExpLinearSeriesTerm γ cℓ 0 k τ +
          ∑' k : ((U : Set ℕ)ᶜ : Set ℕ), realExpLinearSeriesTerm γ cℓ 0 k.1 τ) = 0 := by
      rw [hsplit, mul_zero]
    have hcℓ0 : cℓ 0 = 0 := by simp [cℓ, hc0]
    have hfinU : ∑ k ∈ U, realExpLinearSeriesTerm γ cℓ 0 k τ =
        Real.exp (-μ₀ * τ) * ((∑ k ∈ S, cℓ k) + τ * 0) := by
      rw [Finset.sum_insert h0_notMem, realExpLinearSeriesTerm_apply, hcℓ0,
        Pi.zero_apply, smul_zero, add_zero, smul_zero, zero_add]
      have hfib := sum_realExpLinearSeriesTerm_fiber (lam := γ) (c := cℓ) (d := 0)
        (fun k hk ↦ ((hS k).mp hk).2) τ
      simpa only [Finset.sum_const_zero, mul_zero, add_zero, Pi.zero_apply] using hfib
    rw [mul_add, hfinU, ← mul_assoc, ← Real.exp_add, show μ₀ * τ + -μ₀ * τ = 0 by ring,
      Real.exp_zero, one_mul, ← tsum_mul_left] at hmul0
    refine Eq.trans ?_ hmul0
    rw [mul_zero, add_zero]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [realExpLinearSeriesTerm_apply, Pi.zero_apply, smul_zero, add_zero, smul_eq_mul,
      ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  exact left_eq_zero_of_add_mul_add_tendsto_atTop_zero hident hR

/-- **Two-Spectrum Relaxation Comparison Principle (`ℂ` version)**: if two absolutely summable
relaxation series over positive spectra `γ₁, γ₂ → +∞` agree on `(t₀, t₁)` shifted by `t₀`, then
for any mode `μ₀` satisfying `∀ n, μ₀ ≤ γ₁ n` and `∀ n, μ₀ < γ₂ n`, the `μ₀`-fiber sum of `a₁`
vanishes. -/
theorem principal_fiber_sum_eq_zero_of_two_relaxation_series_eqOn_Ioo
    {γ₁ γ₂ : ℕ → ℝ} (hγ₁_pos : ∀ n, 0 < γ₁ n) (hγ₂_pos : ∀ n, 0 < γ₂ n)
    (hγ₁_top : Tendsto γ₁ atTop atTop) (hγ₂_top : Tendsto γ₂ atTop atTop)
    {a₁ a₂ : ℕ → ℂ} (ha₁ : Summable (fun n ↦ ‖a₁ n‖)) (ha₂ : Summable (fun n ↦ ‖a₂ n‖))
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (heq : ∀ t ∈ Set.Ioo t₀ t₁,
      (∑' n : ℕ, a₁ n * (1 - Complex.exp (-(γ₁ n : ℂ) * ((t - t₀ : ℝ) : ℂ)))) =
        ∑' n : ℕ, a₂ n * (1 - Complex.exp (-(γ₂ n : ℂ) * ((t - t₀ : ℝ) : ℂ))))
    {μ₀ : ℝ} (hμ₁ : ∀ n, μ₀ ≤ γ₁ n) (hμ₂ : ∀ n, μ₀ < γ₂ n)
    (F : Finset ℕ) (hF : ∀ n, n ∈ F ↔ γ₁ n = μ₀) :
    ∑ n ∈ F, a₁ n = 0 := by
  refine principal_fiber_sum_eq_zero_of_two_relaxation_series_eqOn_Ioo_banach
    hγ₁_pos hγ₂_pos hγ₁_top hγ₂_top ha₁ ha₂ ht ?_ hμ₁ hμ₂ F hF
  intro t ht_mem
  have h1 := heq t ht_mem
  have hconv : ∀ (r s : ℝ) (z : ℂ),
      (1 - Real.exp (-r * s)) • z = z * (1 - Complex.exp (-(r : ℂ) * (s : ℂ))) := fun r s z ↦ by
    rw [Complex.real_smul, mul_comm, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
    push_cast; rfl
  simpa only [hconv] using h1

/-- **Two-Spectrum Relaxation Comparison Principle (`ℝ` version)**: real-coefficient version of
`principal_fiber_sum_eq_zero_of_two_relaxation_series_eqOn_Ioo`. -/
theorem principal_fiber_sum_eq_zero_of_two_relaxation_series_eqOn_Ioo_real
    {γ₁ γ₂ : ℕ → ℝ} (hγ₁_pos : ∀ n, 0 < γ₁ n) (hγ₂_pos : ∀ n, 0 < γ₂ n)
    (hγ₁_top : Tendsto γ₁ atTop atTop) (hγ₂_top : Tendsto γ₂ atTop atTop)
    {a₁ a₂ : ℕ → ℝ} (ha₁ : Summable (fun n ↦ |a₁ n|)) (ha₂ : Summable (fun n ↦ |a₂ n|))
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (heq : ∀ t ∈ Set.Ioo t₀ t₁,
      (∑' n : ℕ, a₁ n * (1 - Real.exp (-γ₁ n * (t - t₀)))) =
        ∑' n : ℕ, a₂ n * (1 - Real.exp (-γ₂ n * (t - t₀))))
    {μ₀ : ℝ} (hμ₁ : ∀ n, μ₀ ≤ γ₁ n) (hμ₂ : ∀ n, μ₀ < γ₂ n)
    (F : Finset ℕ) (hF : ∀ n, n ∈ F ↔ γ₁ n = μ₀) :
    ∑ n ∈ F, a₁ n = 0 := by
  refine principal_fiber_sum_eq_zero_of_two_relaxation_series_eqOn_Ioo_banach
    hγ₁_pos hγ₂_pos hγ₁_top hγ₂_top (by simpa [Real.norm_eq_abs] using ha₁)
    (by simpa [Real.norm_eq_abs] using ha₂) ht ?_ hμ₁ hμ₂ F hF
  intro t ht_mem
  simpa only [smul_eq_mul, mul_comm] using heq t ht_mem

/-- Sharpness witness for equal exponents: dropping `StrictMono γ` allows a nonzero `ℓ¹` sequence
whose Dirichlet series vanishes identically on `ℂ`. -/
theorem exists_complexDirichletSeries_eqOn_zero_ne_zero_of_non_strictMono :
    ∃ (γ : ℕ → ℝ) (τ : ℕ → ℂ),
      (∀ n, 0 ≤ γ n) ∧ Monotone γ ∧ γ 0 = 1 ∧ γ 1 = 1 ∧
      Summable (fun n ↦ ‖τ n‖) ∧
      (∀ s : ℂ, complexDirichletSeries γ τ s = 0) ∧
      τ 0 ≠ 0 := by
  let γ : ℕ → ℝ := fun n ↦ if n ≤ 1 then 1 else (n : ℝ)
  let τ : ℕ → ℂ := fun n ↦ if n = 0 then 1 else if n = 1 then -1 else 0
  refine ⟨γ, τ, fun n ↦ by dsimp [γ]; split_ifs <;> positivity, ?_, rfl, rfl, ?_, fun s ↦ ?_,
    by simp [τ]⟩
  · intro m n hmn
    dsimp [γ]
    split_ifs with hm hn hn
    · exact le_rfl
    · exact le_trans (by norm_num : (1 : ℝ) ≤ 2) (by exact_mod_cast (by omega : 2 ≤ n))
    · omega
    · exact Nat.cast_le.mpr hmn
  · refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [τ, hn.1, hn.2]
  · rw [complexDirichletSeries_apply, tsum_eq_sum (s := {0, 1})]
    · simp [γ, τ]
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [τ, hn.1, hn.2]

/-- Sharpness witness for isolated zeros: `1 - 2 * exp (-s)` has infinitely many distinct zeros
`Real.log 2 + 2 * Real.pi * k * Complex.I` in `Complex.openRightHalfPlane`, yet no accumulation
point of
zeros exists anywhere in `ℂ` and `τ 0 = 1 ≠ 0`. -/
theorem complexDirichletSeries_one_sub_two_exp_zeros_witness :
    let γ : ℕ → ℝ := fun n ↦ (n : ℝ)
    let τ : ℕ → ℂ := fun n ↦ if n = 0 then 1 else if n = 1 then -2 else 0
    let z : ℤ → ℂ := fun k ↦ (Real.log 2 : ℂ) + Complex.ofReal (2 * Real.pi * (k : ℝ)) * Complex.I
    0 ≤ γ 0 ∧ StrictMono γ ∧ Summable (fun n ↦ ‖τ n‖) ∧
      (∀ s : ℂ, complexDirichletSeries γ τ s = 1 - 2 * Complex.exp (-s)) ∧
      Function.Injective z ∧
      (∀ k : ℤ, z k ∈ Complex.openRightHalfPlane ∧ complexDirichletSeries γ τ (z k) = 0) ∧
      (∀ s₀ : ℂ, ¬ AccPt s₀
        (Filter.principal {s ∈ Complex.openRightHalfPlane | complexDirichletSeries γ τ s = 0})) ∧
      τ 0 ≠ 0 := by
  dsimp only
  let γ : ℕ → ℝ := fun n ↦ (n : ℝ)
  let τ : ℕ → ℂ := fun n ↦ if n = 0 then 1 else if n = 1 then -2 else 0
  let z : ℤ → ℂ := fun k ↦ (Real.log 2 : ℂ) + Complex.ofReal (2 * Real.pi * (k : ℝ)) * Complex.I
  have heval : ∀ s : ℂ, complexDirichletSeries γ τ s = 1 - 2 * Complex.exp (-s) := fun s ↦ by
    rw [complexDirichletSeries_apply, tsum_eq_sum (s := {0, 1})]
    · simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
        Finset.sum_singleton]
      simp [γ, τ, sub_eq_add_neg]
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [τ, hn.1, hn.2]
  have hsum : Summable (fun n ↦ ‖τ n‖) := by
    refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [τ, hn.1, hn.2]
  refine ⟨by simp, Nat.strictMono_cast, hsum, heval, ?_, fun k ↦ ?_, fun s₀ hacc ↦ ?_,
    by simp⟩
  · intro k₁ k₂ hk
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
    exact Int.cast_injective (mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) him)
  · refine ⟨?_, ?_⟩
    · simp only [Complex.mem_openRightHalfPlane_iff, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero,
        add_zero]
      exact Real.log_pos one_lt_two
    · rw [heval]
      have hexp : Complex.exp (-(z k)) = (2 : ℂ)⁻¹ := by
        have hsplit :
            -(z k) = (-(Real.log 2 : ℂ)) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          simp only [z, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
          push_cast; ring
        rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_neg,
          ← Complex.ofReal_exp, Real.exp_log (by norm_num), Complex.ofReal_ofNat]
      rw [hexp]
      norm_num
  · have han : AnalyticOnNhd ℂ (fun s : ℂ ↦ 1 - 2 * Complex.exp (-s)) univ := fun s _ ↦
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id.neg.cexp)
    have hfreq : ∃ᶠ s in 𝓝[≠] s₀, (1 - 2 * Complex.exp (-s)) = 0 :=
      (accPt_iff_frequently_nhdsNE.mp hacc).mono fun s hs ↦ by rw [← heval s]; exact hs.2
    have h0 := (han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ s₀) hfreq) (Set.mem_univ (0 : ℂ))
    norm_num at h0

end OpenRightHalfPlaneAndDirichlet

section SpectralResolventSeries

open Filter MeasureTheory Metric Set Topology

/-- The spectral resolvent series `∑' n, a n * (γ n : ℂ) * (s + (γ n : ℂ))⁻¹`. -/
@[expose] def spectralResolventSeries (γ : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, a n * (γ n : ℂ) * (s + (γ n : ℂ))⁻¹

/-- Function-level unfolding of `spectralResolventSeries`. -/
lemma spectralResolventSeries_def (γ : ℕ → ℝ) (a : ℕ → ℂ) :
    spectralResolventSeries γ a = fun s ↦ ∑' n : ℕ, a n * (γ n : ℂ) * (s + (γ n : ℂ))⁻¹ :=
  rfl

/-- Pointwise unfolding of `spectralResolventSeries`. -/
@[simp, grind =]
lemma spectralResolventSeries_apply (γ : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) :
    spectralResolventSeries γ a s = ∑' n : ℕ, a n * (γ n : ℂ) * (s + (γ n : ℂ))⁻¹ :=
  rfl

/-- `spectralResolventSeries` vanishes for zero coefficients. -/
lemma spectralResolventSeries_zero_right (γ : ℕ → ℝ) (s : ℂ) :
    spectralResolventSeries γ 0 s = 0 := by
  simp only [spectralResolventSeries_apply, Pi.zero_apply, zero_mul, tsum_zero]

private lemma exists_ball_resolvent_bound {γ : ℕ → ℝ} (hγ : Tendsto γ atTop atTop)
    {s₀ : ℂ} (hs₀ : ∀ n : ℕ, s₀ + (γ n : ℂ) ≠ 0) :
    ∃ (r M : ℝ), 0 < r ∧ 0 ≤ M ∧
      (∀ s ∈ Metric.ball s₀ r, ∀ n : ℕ, s + (γ n : ℂ) ≠ 0) ∧
      (∀ s ∈ Metric.ball s₀ r, ∀ n : ℕ, ‖(γ n : ℂ) * (s + (γ n : ℂ))⁻¹‖ ≤ M) := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hγ) (2 * (‖s₀‖ + 1))
  let r₀ : ℝ := Finset.inf' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun n ↦ (1 / 2 : ℝ) * ‖s₀ + (γ n : ℂ)‖)
  let r : ℝ := min 1 r₀
  have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff _).mpr fun n _ ↦
    mul_pos (by norm_num) (norm_pos_iff.mpr (hs₀ n))
  have hr_pos : 0 < r := lt_min one_pos hr₀_pos
  let M : ℝ := 2 + ∑ n ∈ Finset.range N, 2 * |γ n| / ‖s₀ + (γ n : ℂ)‖
  have hM_nn : 0 ≤ M := add_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hlow_tail : ∀ s ∈ Metric.ball s₀ r, ∀ n ≥ N,
      0 < γ n ∧ (1 / 2 : ℝ) * γ n ≤ ‖s + (γ n : ℂ)‖ := by
    intro s hs n hn
    have hγn : 2 * (‖s₀‖ + 1) ≤ γ n := hN n hn
    have hγn_pos : 0 < γ n := by linarith [norm_nonneg s₀]
    have hdist : ‖s - s₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    have hs_norm : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have h1 : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by
        calc
          ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
          _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
      have h2 : r ≤ 1 := min_le_left _ _
      linarith
    have hrev : ‖(γ n : ℂ)‖ - ‖s‖ ≤ ‖s + (γ n : ℂ)‖ := by
      rw [add_comm]; exact norm_sub_le_norm_add _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγn_pos] at hrev
    exact ⟨hγn_pos, by linarith⟩
  have hlow_head : ∀ s ∈ Metric.ball s₀ r, ∀ n < N,
      0 < ‖s₀ + (γ n : ℂ)‖ ∧ (1 / 2 : ℝ) * ‖s₀ + (γ n : ℂ)‖ ≤ ‖s + (γ n : ℂ)‖ := by
    intro s hs n hn
    have hdist : ‖s - s₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    have hr_le : r ≤ (1 / 2 : ℝ) * ‖s₀ + (γ n : ℂ)‖ :=
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr (by omega)))
    have hrev : ‖s₀ + (γ n : ℂ)‖ - ‖s - s₀‖ ≤ ‖s + (γ n : ℂ)‖ := calc
      ‖s₀ + (γ n : ℂ)‖ - ‖s - s₀‖ = ‖s₀ + (γ n : ℂ)‖ - ‖s₀ - s‖ := by rw [norm_sub_rev]
      _ ≤ ‖(s₀ + (γ n : ℂ)) - (s₀ - s)‖ := norm_sub_norm_le _ _
      _ = ‖s + (γ n : ℂ)‖ := by congr 1; ring
    exact ⟨norm_pos_iff.mpr (hs₀ n), by linarith⟩
  refine ⟨r, M, hr_pos, hM_nn, fun s hs n ↦ ?_, fun s hs n ↦ ?_⟩
  · by_cases hn : N ≤ n
    · obtain ⟨hγp, hlow⟩ := hlow_tail s hs n hn
      exact norm_pos_iff.mp (by linarith)
    · obtain ⟨h0, hlow⟩ := hlow_head s hs n (not_le.mp hn)
      exact norm_pos_iff.mp (by linarith)
  · by_cases hn : N ≤ n
    · obtain ⟨hγp, hlow⟩ := hlow_tail s hs n hn
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγp,
        ← div_eq_mul_inv]
      have h2 : γ n / ‖s + (γ n : ℂ)‖ ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      exact h2.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity))
    · have hn_lt : n < N := not_le.mp hn
      obtain ⟨h0, hlow⟩ := hlow_head s hs n hn_lt
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv]
      have hle_term : |γ n| / ‖s + (γ n : ℂ)‖ ≤ 2 * |γ n| / ‖s₀ + (γ n : ℂ)‖ := by
        rw [div_le_div_iff₀ (by linarith) h0]
        calc
          |γ n| * ‖s₀ + (γ n : ℂ)‖ = 2 * |γ n| * ((1 / 2 : ℝ) * ‖s₀ + (γ n : ℂ)‖) := by ring
          _ ≤ 2 * |γ n| * ‖s + (γ n : ℂ)‖ := mul_le_mul_of_nonneg_left hlow (by positivity)
      have hsum_le : 2 * |γ n| / ‖s₀ + (γ n : ℂ)‖ ≤
          ∑ k ∈ Finset.range N, 2 * |γ k| / ‖s₀ + (γ k : ℂ)‖ :=
        Finset.single_le_sum (f := fun k ↦ 2 * |γ k| / ‖s₀ + (γ k : ℂ)‖)
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hn_lt)
      exact (hle_term.trans hsum_le).trans (le_add_of_nonneg_left (by norm_num))

/-- The resolvent complement `{s : ℂ | ∀ n : ℕ, s + (γ n : ℂ) ≠ 0}` is open whenever
`γ n → +∞`. -/
lemma isOpen_resolventComplement {γ : ℕ → ℝ} (hγ : Tendsto γ atTop atTop) :
    IsOpen {s : ℂ | ∀ n : ℕ, s + (γ n : ℂ) ≠ 0} := by
  rw [Metric.isOpen_iff]
  intro s₀ hs₀
  obtain ⟨r, _, hr_pos, _, hball, _⟩ := exists_ball_resolvent_bound hγ hs₀
  exact ⟨r, hr_pos, hball⟩

/-- Complex analyticity of `spectralResolventSeries γ a` on `{s : ℂ | ∀ n, s + (γ n : ℂ) ≠ 0}`
whenever `γ n → +∞` and `∑ ‖a n‖ < ∞`. -/
theorem analyticOnNhd_spectralResolventSeries {γ : ℕ → ℝ} {a : ℕ → ℂ}
    (hγ : Tendsto γ atTop atTop) (ha : Summable (fun n ↦ ‖a n‖)) :
    AnalyticOnNhd ℂ (spectralResolventSeries γ a) {s : ℂ | ∀ n : ℕ, s + (γ n : ℂ) ≠ 0} := by
  intro s₀ hs₀
  obtain ⟨r, M, hr_pos, _, hball, hbound⟩ := exists_ball_resolvent_bound hγ hs₀
  have hdiff : DifferentiableOn ℂ (spectralResolventSeries γ a) (Metric.ball s₀ r) := by
    have hterm_diff : ∀ n : ℕ,
        DifferentiableOn ℂ (fun s ↦ a n * (γ n : ℂ) * (s + (γ n : ℂ))⁻¹) (Metric.ball s₀ r) := by
      intro n s hs
      have hd : DifferentiableAt ℂ (fun w : ℂ ↦ a n * (γ n : ℂ) * (w + (γ n : ℂ))⁻¹) s :=
        (differentiableAt_const _).mul
          ((differentiableAt_id.add_const (γ n : ℂ)).inv (hball s hs n))
      exact hd.differentiableWithinAt
    have hmaj : Summable (fun n : ℕ ↦ ‖a n‖ * M) := ha.mul_right M
    have hle : ∀ (n : ℕ) (s : ℂ), s ∈ Metric.ball s₀ r →
        ‖a n * (γ n : ℂ) * (s + (γ n : ℂ))⁻¹‖ ≤ ‖a n‖ * M := fun n s hs ↦ by
      rw [mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound s hs n) (norm_nonneg _)
    simpa only [spectralResolventSeries_def] using
      Complex.differentiableOn_tsum_of_summable_norm hmaj hterm_diff Metric.isOpen_ball hle
  exact hdiff.analyticAt (Metric.ball_mem_nhds s₀ hr_pos)

/-- Complex analyticity of `spectralResolventSeries γ a` on `Complex.openRightHalfPlane` whenever
`∀ n, 0 < γ n`, `γ n → +∞`, and `∑ ‖a n‖ < ∞`. -/
theorem analyticOnNhd_spectralResolventSeries_openRightHalfPlane {γ : ℕ → ℝ} {a : ℕ → ℂ}
    (hγ_pos : ∀ n, 0 < γ n) (hγ_top : Tendsto γ atTop atTop)
    (ha : Summable (fun n ↦ ‖a n‖)) :
    AnalyticOnNhd ℂ (spectralResolventSeries γ a) Complex.openRightHalfPlane := by
  refine (analyticOnNhd_spectralResolventSeries hγ_top ha).mono fun s hs n ↦ ?_
  have hre : 0 < (s + (γ n : ℂ)).re := by
    simpa only [Complex.add_re, Complex.ofReal_re] using
      add_pos (Complex.mem_openRightHalfPlane_iff.mp hs) (hγ_pos n)
  exact fun h0 ↦ hre.ne' (by rw [h0, Complex.zero_re])

/-- Uniform norm bound `‖spectralResolventSeries γ a s‖ ≤ ∑' n, ‖a n‖` on `{s : ℂ | 0 ≤ s.re}`
when `∀ n, 0 < γ n` and `∑ ‖a n‖ < ∞`. -/
theorem norm_spectralResolventSeries_le {γ : ℕ → ℝ} {a : ℕ → ℂ}
    (hγ_pos : ∀ n, 0 < γ n) (ha : Summable (fun n ↦ ‖a n‖)) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖spectralResolventSeries γ a s‖ ≤ ∑' n : ℕ, ‖a n‖ := by
  have hle_term : ∀ n : ℕ, ‖a n * (γ n : ℂ) * (s + (γ n : ℂ))⁻¹‖ ≤ ‖a n‖ := fun n ↦ by
    have hre : γ n ≤ (s + (γ n : ℂ)).re := by
      simpa only [Complex.add_re, Complex.ofReal_re] using le_add_of_nonneg_left hs
    have hnorm_ge : γ n ≤ ‖s + (γ n : ℂ)‖ := hre.trans (Complex.re_le_norm _)
    have hpos : 0 < ‖s + (γ n : ℂ)‖ := lt_of_lt_of_le (hγ_pos n) hnorm_ge
    rw [mul_assoc, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hγ_pos n)]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [← div_eq_mul_inv, div_le_one hpos]
    exact hnorm_ge
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖a n * (γ n : ℂ) * (s + (γ n : ℂ))⁻¹‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term ha
  rw [spectralResolventSeries_apply]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hle_term ha)

/-- Right-half-plane complex analyticity of a windowed series of spectral resolvent series
`s ↦ ∑' k : ι, (exp (-t_lo k * s) - exp (-t_hi k * s)) * spectralResolventSeries γ (a k) s`. -/
theorem analyticOnNhd_windowedSpectralResolventSeries {ι : Type*}
    {t_lo t_hi : ι → ℝ} (ht_lo : ∀ k, 0 ≤ t_lo k) (ht_hi : ∀ k, 0 ≤ t_hi k)
    {γ : ℕ → ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_top : Tendsto γ atTop atTop)
    {a : ι → ℕ → ℂ} (ha : Summable (fun p : ι × ℕ ↦ ‖a p.1 p.2‖)) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∑' k : ι,
        (Complex.exp (-(t_lo k : ℂ) * s) - Complex.exp (-(t_hi k : ℂ) * s)) *
          spectralResolventSeries γ (a k) s)
      Complex.openRightHalfPlane := by
  have ha_k : ∀ k : ι, Summable (fun n : ℕ ↦ ‖a k n‖) := fun k ↦ ha.prod_factor k
  have hmaj : Summable (fun k : ι ↦ 2 * ∑' n : ℕ, ‖a k n‖) := ha.prod.mul_left 2
  have hterm_diff : ∀ k : ι,
      DifferentiableOn ℂ
        (fun s : ℂ ↦ (Complex.exp (-(t_lo k : ℂ) * s) - Complex.exp (-(t_hi k : ℂ) * s)) *
          spectralResolventSeries γ (a k) s)
        Complex.openRightHalfPlane := fun k ↦ by
    have hexp_diff : DifferentiableOn ℂ
        (fun s : ℂ ↦ Complex.exp (-(t_lo k : ℂ) * s) - Complex.exp (-(t_hi k : ℂ) * s))
        Complex.openRightHalfPlane :=
      (((differentiable_id.const_mul _).cexp).sub
        ((differentiable_id.const_mul _).cexp)).differentiableOn
    have hres_diff :
        DifferentiableOn ℂ (spectralResolventSeries γ (a k)) Complex.openRightHalfPlane :=
      (analyticOnNhd_spectralResolventSeries_openRightHalfPlane
        hγ_pos hγ_top (ha_k k)).differentiableOn
    exact hexp_diff.mul hres_diff
  have hbound : ∀ (k : ι) (s : ℂ), s ∈ Complex.openRightHalfPlane →
      ‖(Complex.exp (-(t_lo k : ℂ) * s) - Complex.exp (-(t_hi k : ℂ) * s)) *
        spectralResolventSeries γ (a k) s‖ ≤ 2 * ∑' n : ℕ, ‖a k n‖ := by
    intro k s hs
    have hs_pos : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
    have h1 : ‖Complex.exp (-(t_lo k : ℂ) * s)‖ ≤ 1 := by
      rw [Complex.norm_exp, show (-(t_lo k : ℂ) * s).re = -t_lo k * s.re by simp]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ht_lo k)) hs_pos.le)
    have h2 : ‖Complex.exp (-(t_hi k : ℂ) * s)‖ ≤ 1 := by
      rw [Complex.norm_exp, show (-(t_hi k : ℂ) * s).re = -t_hi k * s.re by simp]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ht_hi k)) hs_pos.le)
    have hdiff_le : ‖Complex.exp (-(t_lo k : ℂ) * s) - Complex.exp (-(t_hi k : ℂ) * s)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    rw [norm_mul]
    exact mul_le_mul hdiff_le (norm_spectralResolventSeries_le hγ_pos (ha_k k) hs_pos.le)
      (norm_nonneg _) (by norm_num)
  exact (Complex.differentiableOn_tsum_of_summable_norm hmaj hterm_diff
    Complex.isOpen_openRightHalfPlane hbound).analyticOnNhd Complex.isOpen_openRightHalfPlane

private lemma abs_one_sub_exp_neg_le_one {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    |1 - Real.exp (-γ * t)| ≤ 1 := by
  have h1 : 0 < Real.exp (-γ * t) := Real.exp_pos _
  have h2 : Real.exp (-γ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) ht)
  rw [abs_of_nonneg (sub_nonneg.mpr h2)]
  linarith

private lemma summable_mul_one_sub_cexp {γ : ℕ → ℝ} {a : ℕ → ℂ}
    (hγ : ∀ n, 0 < γ n) (ha : Summable (fun n ↦ ‖a n‖)) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ ↦ a n * (1 - (Real.exp (-γ n * t) : ℂ))) := by
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ha).of_norm
  rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_one_sub_exp_neg_le_one (hγ n).le ht)

private lemma measurable_tsum_one_sub_cexp {γ : ℕ → ℝ} {a : ℕ → ℂ}
    (hγ : ∀ n, 0 < γ n) (ha : Summable (fun n ↦ ‖a n‖)) :
    Measurable
      (fun t : ℝ ↦ if 0 ≤ t then ∑' n : ℕ, a n * (1 - (Real.exp (-γ n * t) : ℂ)) else 0) := by
  let G : ℕ → ℝ → ℂ := fun N t ↦
    if 0 ≤ t then ∑ n ∈ Finset.range N, a n * (1 - (Real.exp (-γ n * t) : ℂ)) else 0
  have hG_meas : ∀ N, Measurable (G N) := fun N ↦
    Measurable.ite measurableSet_Ici
      (Finset.measurable_sum _ fun n _ ↦ measurable_const.mul
        (measurable_const.sub (Complex.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))))
      measurable_const
  refine measurable_of_tendsto_metrizable hG_meas (tendsto_pi_nhds.mpr fun t ↦ ?_)
  by_cases ht : 0 ≤ t
  · have hG : ∀ N, G N t = ∑ n ∈ Finset.range N, a n * (1 - (Real.exp (-γ n * t) : ℂ)) :=
      fun N ↦ by dsimp only [G]; split_ifs; rfl
    have h_lim : (if 0 ≤ t then ∑' n : ℕ, a n * (1 - (Real.exp (-γ n * t) : ℂ)) else 0) =
        ∑' n : ℕ, a n * (1 - (Real.exp (-γ n * t) : ℂ)) := by split_ifs; rfl
    simp_rw [hG, h_lim]
    exact (summable_mul_one_sub_cexp hγ ha ht).hasSum.tendsto_sum_nat
  · have hG : ∀ N, G N t = 0 := fun N ↦ by dsimp only [G]; split_ifs; rfl
    have h_lim : (if 0 ≤ t then ∑' n : ℕ, a n * (1 - (Real.exp (-γ n * t) : ℂ)) else 0) = 0 := by
      split_ifs; rfl
    simp_rw [hG, h_lim]
    exact tendsto_const_nhds

/-- Unilateral Laplace transform of `t ↦ ∑' n, a n * (1 - exp (-γ n * t))` on
`Complex.openRightHalfPlane`. -/
theorem integral_cexp_neg_mul_tsum_one_sub_cexp_eq {γ : ℕ → ℝ} {a : ℕ → ℂ}
    (hγ_pos : ∀ n, 0 < γ n) (ha : Summable (fun n ↦ ‖a n‖))
    {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    (∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-s * (t : ℂ)) * (∑' n : ℕ, a n * (1 - (Real.exp (-γ n * t) : ℂ)))) =
      s⁻¹ * spectralResolventSeries γ a s := by
  have hs_pos : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
  have hs_ne : s ≠ 0 := fun h0 ↦ hs_pos.ne' (by rw [h0, Complex.zero_re])
  let F : ℕ → ℝ → ℂ := fun n t ↦
    Complex.exp (-s * (t : ℂ)) * (a n * (1 - (Real.exp (-γ n * t) : ℂ)))
  have hF_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      Complex.exp (-s * (t : ℂ)) * (∑' n : ℕ, a n * (1 - (Real.exp (-γ n * t) : ℂ))) =
        ∑' n : ℕ, F n t := fun t ht ↦ by
    simpa only [F] using ((summable_mul_one_sub_cexp hγ_pos ha ht.le).tsum_mul_left _).symm
  have hF_split_eq : ∀ n (t : ℝ),
      a n * Complex.exp (-s * (t : ℂ)) - a n * Complex.exp (-(s + (γ n : ℂ)) * (t : ℂ)) =
        F n t := fun n t ↦ by
    have hexp_mul : Complex.exp (-s * (t : ℂ)) * (Real.exp (-γ n * t) : ℂ) =
        Complex.exp (-(s + (γ n : ℂ)) * (t : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp only [F]
    rw [← hexp_mul]; ring
  have hre1 : (-s).re < 0 := by rw [Complex.neg_re]; linarith
  have hre2 : ∀ n, (-(s + (γ n : ℂ))).re < 0 := fun n ↦ by
    rw [Complex.neg_re, Complex.add_re, Complex.ofReal_re]; linarith [hγ_pos n]
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦ by
    have h1 := (integrableOn_exp_mul_complex_Ioi hre1 0).const_mul (a n)
    have h2 := (integrableOn_exp_mul_complex_Ioi (hre2 n) 0).const_mul (a n)
    exact Integrable.congr (h1.sub h2) (ae_of_all _ (hF_split_eq n))
  have hF_norm_le : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ ≤ ‖a n‖ / s.re := fun n ↦ by
    have hdom : IntegrableOn (fun t : ℝ ↦ ‖a n‖ * Real.exp (-s.re * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) 0).const_mul ‖a n‖
    have hle : (∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) ≤
        ∫ t in Set.Ioi (0 : ℝ), ‖a n‖ * Real.exp (-s.re * t) := by
      refine setIntegral_mono_on (hF_int n).norm hdom measurableSet_Ioi fun t ht ↦ ?_
      dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        mul_comm (Real.exp _), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (Real.exp_pos _).le
          (abs_one_sub_exp_neg_le_one (hγ_pos n).le ht.le))
        (norm_nonneg _)
    refine hle.trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -s.re < 0) 0,
      mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]
  have hF_sum_norm : Summable (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hF_norm_le (ha.div_const s.re)
  have hswap := (integral_tsum_of_summable_integral_norm hF_int hF_sum_norm).symm
  have hterm_val : ∀ n : ℕ,
      (∫ t in Set.Ioi (0 : ℝ), F n t) = s⁻¹ * (a n * (γ n : ℂ) * (s + (γ n : ℂ))⁻¹) := by
    intro n
    have hsg_ne : s + (γ n : ℂ) ≠ 0 := fun h0 ↦ (add_pos hs_pos (hγ_pos n)).ne'
      (by rw [← Complex.ofReal_re (γ n), ← Complex.add_re, h0, Complex.zero_re])
    have heq_int : ∫ t in Set.Ioi (0 : ℝ), F n t =
        ∫ t in Set.Ioi (0 : ℝ),
          (a n * Complex.exp (-s * (t : ℂ)) - a n * Complex.exp (-(s + (γ n : ℂ)) * (t : ℂ))) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (hF_split_eq n t).symm
    rw [heq_int, integral_sub ((integrableOn_exp_mul_complex_Ioi hre1 0).const_mul (a n))
      ((integrableOn_exp_mul_complex_Ioi (hre2 n) 0).const_mul (a n)),
      integral_const_mul, integral_const_mul,
      integral_exp_mul_complex_Ioi hre1 0, integral_exp_mul_complex_Ioi (hre2 n) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
    field_simp [hs_ne, hsg_ne]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hF_eq, hswap]
  simp_rw [hterm_val]
  rw [tsum_mul_left, spectralResolventSeries_apply]

private lemma integral_cexp_neg_mul_Ico {s : ℂ} (hs : s ≠ 0) {t_lo t_hi : ℝ} (hle : t_lo ≤ t_hi) :
    (∫ u in Set.Ico t_lo t_hi, Complex.exp (-s * (u : ℂ))) =
      s⁻¹ * (Complex.exp (-(t_lo : ℂ) * s) - Complex.exp (-(t_hi : ℂ) * s)) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hderiv : ∀ u ∈ Set.uIcc t_lo t_hi,
      HasDerivAt (fun x : ℝ ↦ -s⁻¹ * Complex.exp (-s * (x : ℂ)))
        (Complex.exp (-s * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s)
    refine (h1.cexp.const_mul (-s⁻¹)).congr_deriv ?_
    calc
      -s⁻¹ * (Complex.exp (-s * (u : ℂ)) * -s) = (s⁻¹ * s) * Complex.exp (-s * (u : ℂ)) := by ring
      _ = Complex.exp (-s * (u : ℂ)) := by rw [inv_mul_cancel₀ hs, one_mul]
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ))) volume t_lo t_hi :=
    (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-s * (u : ℂ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_u,
    show -s * (t_hi : ℂ) = -(t_hi : ℂ) * s by ring,
    show -s * (t_lo : ℂ) = -(t_lo : ℂ) * s by ring]
  ring

/-- Unilateral Laplace transform of the window convolution against
`τ ↦ ∑' n, a n * (1 - exp (-γ n * τ))` on `Complex.openRightHalfPlane`. -/
theorem integral_cexp_neg_mul_window_conv_eq {γ : ℕ → ℝ} {a : ℕ → ℂ}
    (hγ_pos : ∀ n, 0 < γ n) (ha : Summable (fun n ↦ ‖a n‖))
    {t_lo t_hi : ℝ} (ht_lo : 0 ≤ t_lo) (ht_le : t_lo ≤ t_hi)
    {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    (∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-s * (t : ℂ)) *
        (∫ τ in Set.Ioc (0 : ℝ) t,
          (Set.Ico t_lo t_hi).indicator
            (fun _ ↦ ∑' n : ℕ, a n * (1 - (Real.exp (-γ n * τ) : ℂ))) (t - τ))) =
      (s⁻¹ ^ 2) * (Complex.exp (-(t_lo : ℂ) * s) - Complex.exp (-(t_hi : ℂ) * s)) *
        spectralResolventSeries γ a s := by
  have hs_pos : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
  have hs_ne : s ≠ 0 := fun h0 ↦ hs_pos.ne' (by rw [h0, Complex.zero_re])
  let g₀ : ℝ → ℂ := fun τ ↦
    if 0 ≤ τ then ∑' n : ℕ, a n * (1 - (Real.exp (-γ n * τ) : ℂ)) else 0
  have hg₀_eq : ∀ {τ : ℝ}, 0 ≤ τ →
      g₀ τ = ∑' n : ℕ, a n * (1 - (Real.exp (-γ n * τ) : ℂ)) := fun hτ ↦ by
    dsimp only [g₀]; split_ifs; rfl
  let A : ℝ := ∑' n : ℕ, ‖a n‖
  have hA_nn : 0 ≤ A := tsum_nonneg fun _ ↦ norm_nonneg _
  have hg₀_bound : ∀ τ : ℝ, ‖g₀ τ‖ ≤ A := fun τ ↦ by
    by_cases hτ : 0 ≤ τ
    · rw [hg₀_eq hτ]
      have hnorm : Summable (fun n : ℕ ↦ ‖a n * (1 - (Real.exp (-γ n * τ) : ℂ))‖) :=
        (summable_mul_one_sub_cexp hγ_pos ha hτ).norm
      refine (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun n ↦ ?_) ha)
      rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_one_sub_exp_neg_le_one (hγ_pos n).le hτ)
    · have h0 : g₀ τ = 0 := by dsimp only [g₀]; split_ifs; rfl
      rw [h0, norm_zero]
      exact hA_nn
  let F : ℝ → ℝ → ℂ := fun t τ ↦
    Complex.exp (-s * (t : ℂ)) * (Set.Ico t_lo t_hi).indicator (fun _ ↦ g₀ τ) (t - τ)
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hF_meas_full : Measurable (Function.uncurry F) := by
    let S : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Set.Ico t_lo t_hi
    have hS : MeasurableSet S := measurableSet_Ico.preimage (measurable_fst.sub measurable_snd)
    have hFu : Function.uncurry F =
        S.indicator (fun p : ℝ × ℝ ↦ Complex.exp (-s * (p.1 : ℂ)) * g₀ p.2) := by
      ext ⟨t, τ⟩
      by_cases h : t - τ ∈ Set.Ico t_lo t_hi
      · simp [Function.uncurry, F, S, h]
      · simp [Function.uncurry, F, S, h]
    rw [hFu]
    refine Measurable.indicator ?_ hS
    exact (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))).mul
      ((measurable_tsum_one_sub_cexp hγ_pos ha).comp measurable_snd)
  have hF_int_left : ∀ τ : ℝ, Integrable (fun t ↦ F t τ) μ := fun τ ↦ by
    have hmeas : AEStronglyMeasurable (fun t ↦ F t τ) μ :=
      (hF_meas_full.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hdom : Integrable (fun t : ℝ ↦ A * Real.exp (-s.re * t)) μ :=
      (integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) 0).const_mul A
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp, show (-s * (t : ℂ)).re = -s.re * t by simp, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Set.indicator_apply]
    split_ifs
    · exact hg₀_bound τ
    · rw [norm_zero]; exact hA_nn
  have hF_int_norm : Integrable (fun τ ↦ ∫ t, ‖F t τ‖ ∂μ) μ := by
    have hmeas_norm : AEStronglyMeasurable (fun τ ↦ ∫ t, ‖F t τ‖ ∂μ) μ :=
      hF_meas_full.aestronglyMeasurable.prod_swap.norm.integral_prod_right'
    have hdom :
        Integrable (fun τ : ℝ ↦ (volume.real (Set.Ico t_lo t_hi) * A) * Real.exp (-s.re * τ)) μ :=
      (integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) 0).const_mul _
    refine hdom.mono' hmeas_norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ_pos : 0 < τ := hτ
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have h_all : ∫ t, ‖F t τ‖ ∂μ = ∫ t : ℝ, ‖F t τ‖ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      have hnot : t - τ ∉ Set.Ico t_lo t_hi := fun hm ↦
        ht (show 0 < t by linarith [hm.1, hτ_pos, ht_lo])
      simp [F, Set.indicator_of_notMem hnot]
    have h_ico : ∫ t : ℝ, ‖F t τ‖ =
        ∫ u in Set.Ico t_lo t_hi, Real.exp (-s.re * (u + τ)) * ‖g₀ τ‖ := by
      rw [← integral_add_right_eq_self (fun t ↦ ‖F t τ‖) τ,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu ↦ by
          dsimp only [F]
          rw [add_sub_cancel_right, Set.indicator_of_notMem hu, mul_zero, norm_zero])]
      refine setIntegral_congr_fun measurableSet_Ico fun u hu ↦ ?_
      dsimp only [F]
      rw [add_sub_cancel_right, Set.indicator_of_mem hu, norm_mul, Complex.norm_exp]
      congr 1; simp
    have h_const_int : IntegrableOn (fun _ : ℝ ↦ A * Real.exp (-s.re * τ)) (Set.Ico t_lo t_hi) :=
      integrableOn_const (hs := measure_Ico_lt_top.ne)
    have h_u_le : ∀ u ∈ Set.Ico t_lo t_hi,
        Real.exp (-s.re * (u + τ)) * ‖g₀ τ‖ ≤ A * Real.exp (-s.re * τ) := fun u hu ↦ by
      have hu_nn : 0 ≤ u := ht_lo.trans hu.1
      rw [show -s.re * (u + τ) = -s.re * u + -s.re * τ by ring, Real.exp_add]
      have h1 : Real.exp (-s.re * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_pos.le) hu_nn)
      calc
        Real.exp (-s.re * u) * Real.exp (-s.re * τ) * ‖g₀ τ‖
          ≤ 1 * Real.exp (-s.re * τ) * A := by gcongr; exact hg₀_bound τ
        _ = A * Real.exp (-s.re * τ) := by ring
    have h_int_u : IntegrableOn (fun u : ℝ ↦ Real.exp (-s.re * (u + τ)) * ‖g₀ τ‖)
        (Set.Ico t_lo t_hi) := by
      have hcont_u : Continuous fun u : ℝ ↦ Real.exp (-s.re * (u + τ)) * ‖g₀ τ‖ := by fun_prop
      refine h_const_int.mono' hcont_u.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
      exact h_u_le u hu
    have h_mono : (∫ u in Set.Ico t_lo t_hi, Real.exp (-s.re * (u + τ)) * ‖g₀ τ‖) ≤
        ∫ _ in Set.Ico t_lo t_hi, A * Real.exp (-s.re * τ) :=
      setIntegral_mono_on h_int_u h_const_int measurableSet_Ico h_u_le
    rw [h_all, h_ico]
    exact h_mono.trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_assoc])
  have hF_prod : Integrable (Function.uncurry F) (μ.prod μ) :=
    (integrable_prod_iff' hF_meas_full.aestronglyMeasurable).mpr
      ⟨ae_of_all _ hF_int_left, hF_int_norm⟩
  have hLHS : (∫ t in Set.Ioi (0 : ℝ), ∫ τ in Set.Ioi (0 : ℝ), F t τ) =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) *
        (∫ τ in Set.Ioc (0 : ℝ) t,
          (Set.Ico t_lo t_hi).indicator
            (fun _ ↦ ∑' n : ℕ, a n * (1 - (Real.exp (-γ n * τ) : ℂ))) (t - τ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have h_eq_ioc : (∫ τ in Set.Ioi (0 : ℝ), F t τ) = ∫ τ in Set.Ioc (0 : ℝ) t, F t τ := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
      by_cases hτ0 : 0 < τ
      · by_cases hτt : τ ≤ t
        · simp [Set.mem_Ioi.mpr hτ0, Set.mem_Ioc.mpr ⟨hτ0, hτt⟩]
        · have hnot : t - τ ∉ Set.Ico t_lo t_hi := fun hm ↦ hτt (by linarith [hm.1, ht_lo])
          simp [Set.mem_Ioi.mpr hτ0, Set.mem_Ioc, hτt, F, Set.indicator_of_notMem hnot]
      · simp [Set.mem_Ioi, Set.mem_Ioc, hτ0]
    rw [h_eq_ioc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    dsimp only [F]
    rw [hg₀_eq hτ.1.le]
  have hRHS : (∫ τ in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), F t τ) =
      (s⁻¹ ^ 2) * (Complex.exp (-(t_lo : ℂ) * s) - Complex.exp (-(t_hi : ℂ) * s)) *
        spectralResolventSeries γ a s := by
    have h_inner : ∀ τ ∈ Set.Ioi (0 : ℝ),
        (∫ t in Set.Ioi (0 : ℝ), F t τ) =
          (∫ u in Set.Ico t_lo t_hi, Complex.exp (-s * (u : ℂ))) *
            (Complex.exp (-s * (τ : ℂ)) * g₀ τ) := by
      intro τ hτ
      have hτ_pos : 0 < τ := hτ
      have h_all : (∫ t in Set.Ioi (0 : ℝ), F t τ) = ∫ t : ℝ, F t τ := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
        have hnot : t - τ ∉ Set.Ico t_lo t_hi := fun hm ↦
          ht (show 0 < t by linarith [hm.1, hτ_pos, ht_lo])
        simp [F, Set.indicator_of_notMem hnot]
      have h_ico : (∫ t : ℝ, F t τ) =
          ∫ u in Set.Ico t_lo t_hi,
            Complex.exp (-s * (u : ℂ)) * (Complex.exp (-s * (τ : ℂ)) * g₀ τ) := by
        rw [← integral_add_right_eq_self (fun t ↦ F t τ) τ,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu ↦ by
            dsimp only [F]
            rw [add_sub_cancel_right, Set.indicator_of_notMem hu, mul_zero])]
        refine setIntegral_congr_fun measurableSet_Ico fun u hu ↦ ?_
        dsimp only [F]
        rw [add_sub_cancel_right, Set.indicator_of_mem hu, Complex.ofReal_add, mul_add,
          Complex.exp_add]
        ring
      rw [h_all, h_ico, integral_mul_const]
    rw [setIntegral_congr_fun measurableSet_Ioi h_inner, integral_const_mul,
      integral_cexp_neg_mul_Ico hs_ne ht_le,
      setIntegral_congr_fun measurableSet_Ioi (fun τ hτ ↦ by rw [hg₀_eq hτ.le]),
      integral_cexp_neg_mul_tsum_one_sub_cexp_eq hγ_pos ha hs]
    ring
  rw [← hLHS, ← hRHS]
  exact integral_integral_swap hF_prod

end SpectralResolventSeries

section ResolventLaplaceFiberUniqueness

open Filter MeasureTheory Set Topology

private lemma summable_real_mul_one_sub_exp {γ b : ℕ → ℝ}
    (hγ : ∀ n, 0 < γ n) (hb : Summable (fun n ↦ |b n|)) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ ↦ b n * (1 - Real.exp (-γ n * t))) := by
  refine (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hb).of_abs
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_one_sub_exp_neg_le_one (hγ n).le ht)

private lemma fiber_sum_eq_zero_of_exp_mul_realResolvent_tendsto_zero
    {γ : ℕ → ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_top : Tendsto γ atTop atTop)
    {b : ℕ → ℝ} (hb : Summable (fun n ↦ |b n|))
    {ε : ℝ} (hε : 0 < ε)
    (htend : Tendsto (fun k : ℕ ↦ Real.exp (ε * ((k : ℝ) + 1)) *
      ∑' n : ℕ, b n * γ n * (((k : ℝ) + 1) + γ n)⁻¹) atTop (𝓝 0))
    (μ₀ : ℝ) (F : Finset ℕ) (hF : ∀ n, n ∈ F ↔ γ n = μ₀) :
    ∑ n ∈ F, b n = 0 := by
  by_cases hF_empty : F = ∅
  · simp [hF_empty]
  obtain ⟨n₀, hn₀⟩ := Finset.nonempty_iff_ne_empty.mpr hF_empty
  have hμ₀_pos : 0 < μ₀ := by rw [← (hF n₀).mp hn₀]; exact hγ_pos n₀
  let H : ℝ → ℝ := fun t ↦ if 0 ≤ t then ∑' n : ℕ, b n * (1 - Real.exp (-γ n * t)) else 0
  have hH_eq : ∀ {t : ℝ}, 0 ≤ t → H t = ∑' n : ℕ, b n * (1 - Real.exp (-γ n * t)) :=
    fun ht ↦ by dsimp only [H]; split_ifs; rfl
  have hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ici 0)) := by
    let G : ℕ → ℝ → ℝ := fun N t ↦
      if 0 ≤ t then ∑ n ∈ Finset.range N, b n * (1 - Real.exp (-γ n * t)) else 0
    have hG_meas : ∀ N, Measurable (G N) := fun N ↦
      Measurable.ite measurableSet_Ici
        (Finset.measurable_sum _ fun n _ ↦ measurable_const.mul
          (measurable_const.sub (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_id))))
        measurable_const
    refine (measurable_of_tendsto_metrizable hG_meas
      (tendsto_pi_nhds.mpr fun t ↦ ?_)).aestronglyMeasurable
    by_cases ht : 0 ≤ t
    · have hG : ∀ N, G N t = ∑ n ∈ Finset.range N, b n * (1 - Real.exp (-γ n * t)) := fun N ↦ by
        dsimp only [G]; split_ifs; rfl
      have hH : H t = ∑' n : ℕ, b n * (1 - Real.exp (-γ n * t)) := hH_eq ht
      simp_rw [hG, hH]
      exact (summable_real_mul_one_sub_exp hγ_pos hb ht).hasSum.tendsto_sum_nat
    · have hG : ∀ N, G N t = 0 := fun N ↦ by dsimp only [G]; split_ifs; rfl
      have hH : H t = 0 := by dsimp only [H]; split_ifs; rfl
      simp_rw [hG, hH]
      exact tendsto_const_nhds
  let M : ℝ := ∑' n : ℕ, |b n|
  have hH_bdd : ∀ᵐ t ∂volume.restrict (Set.Ici 0), |H t| ≤ M := by
    refine ae_of_all _ fun t ↦ ?_
    by_cases ht : 0 ≤ t
    · rw [hH_eq ht]
      have hnorm : Summable (fun n : ℕ ↦ ‖b n * (1 - Real.exp (-γ n * t))‖) :=
        (summable_real_mul_one_sub_exp hγ_pos hb ht).norm
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun n ↦ ?_) hb)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_one_sub_exp_neg_le_one (hγ_pos n).le ht)
    · have h0 : H t = 0 := by dsimp only [H]; split_ifs; rfl
      rw [h0, abs_zero]
      exact tsum_nonneg fun _ ↦ abs_nonneg _
  let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hlam0 : 0 < lam 0 := by simp [lam]
  have hlam_sep : ∀ k, lam k + 1 ≤ lam (k + 1) := fun k ↦ by dsimp [lam]; push_cast; linarith
  have hlam_div : ¬ Summable (fun k : ℕ ↦ 1 / lam k) := fun hsum ↦
    Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp
      (hsum.congr fun k ↦ by simp [lam, one_div]))
  have h_lap_eq : ∀ k : ℕ,
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam k * t) * H t) =
        (lam k)⁻¹ * ∑' n : ℕ, b n * γ n * (lam k + γ n)⁻¹ := fun k ↦ by
    have hr_pos : 0 < lam k := by dsimp [lam]; positivity
    have hC := integral_cexp_neg_mul_tsum_one_sub_cexp_eq hγ_pos
      (a := fun n ↦ (b n : ℂ)) (by simpa [Complex.norm_real, Real.norm_eq_abs] using hb)
      (s := (lam k : ℂ)) (by simpa [Complex.mem_openRightHalfPlane_iff] using hr_pos)
    have hLHS_ofReal : (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-(lam k : ℂ) * (t : ℂ)) *
          (∑' n : ℕ, (b n : ℂ) * (1 - (Real.exp (-γ n * t) : ℂ)))) =
        ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam k * t) * H t : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [hH_eq ht.le, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_tsum]
      congr 1
      · push_cast; rfl
      · refine tsum_congr fun n ↦ ?_
        rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    have hRHS_ofReal : (lam k : ℂ)⁻¹ * spectralResolventSeries γ (fun n ↦ (b n : ℂ)) (lam k : ℂ) =
        (((lam k)⁻¹ * ∑' n : ℕ, b n * γ n * (lam k + γ n)⁻¹ : ℝ) : ℂ) := by
      rw [spectralResolventSeries_apply, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_tsum]
      congr 1
      exact tsum_congr fun n ↦ by push_cast; rfl
    rw [hLHS_ofReal, hRHS_ofReal] at hC
    exact Complex.ofReal_inj.mp hC
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _
    (by simpa only [abs_zero] using htend.abs :
      Tendsto (fun k : ℕ ↦
        |Real.exp (ε * lam k) * ∑' n : ℕ, b n * γ n * (lam k + γ n)⁻¹|) atTop (𝓝 0))).bddAbove
  have h_lap_bound : ∀ k : ℕ,
      |∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam k * t) * H t| ≤ C * Real.exp (-ε * lam k) := by
    intro k
    have hlam_ge : 1 ≤ lam k := by dsimp [lam]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hCk : |Real.exp (ε * lam k) * ∑' n : ℕ, b n * γ n * (lam k + γ n)⁻¹| ≤ C :=
      hC (Set.mem_range_self k)
    rw [h_lap_eq k, abs_mul, abs_of_pos (inv_pos.mpr (by dsimp [lam]; positivity))]
    calc
      (lam k)⁻¹ * |∑' n : ℕ, b n * γ n * (lam k + γ n)⁻¹|
        ≤ 1 * |∑' n : ℕ, b n * γ n * (lam k + γ n)⁻¹| :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hlam_ge) (abs_nonneg _)
      _ = Real.exp (-ε * lam k) *
            |Real.exp (ε * lam k) * ∑' n : ℕ, b n * γ n * (lam k + γ n)⁻¹| := by
          rw [one_mul, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-ε * lam k) * C := mul_le_mul_of_nonneg_left hCk (Real.exp_pos _).le
      _ = C * Real.exp (-ε * lam k) := mul_comm _ _
  have hae : H =ᵐ[volume.restrict (Set.Ioo 0 ε)] 0 :=
    MeasureTheory.ae_eq_zero_Ioo_of_laplace_exp_bound_muntz
      hH_meas hH_bdd hlam0 one_pos hlam_sep hlam_div h_lap_bound
  have hcont_H : ContinuousOn H (Set.Ioo 0 ε) := by
    have hcont_tsum : ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, b n * (1 - Real.exp (-γ n * t)))
        (Set.Ioi 0) := by
      refine continuousOn_tsum (fun n ↦ (by fun_prop : Continuous fun t : ℝ ↦
        b n * (1 - Real.exp (-γ n * t))).continuousOn) hb fun n t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_one_sub_exp_neg_le_one (hγ_pos n).le ht.le)
    exact (hcont_tsum.mono Set.Ioo_subset_Ioi_self).congr fun t ht ↦ hH_eq ht.1.le
  have hpt_H : ∀ t ∈ Set.Ioo 0 ε, H t = 0 :=
    Measure.eqOn_Ioo_of_ae_eq volume hae hcont_H continuousOn_const
  let γ' : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | n + 1 => γ n
  let b' : ℕ → ℝ := fun k ↦ match k with | 0 => ∑' n : ℕ, b n | n + 1 => -b n
  have hγ'_nn : ∀ k, 0 ≤ γ' k := fun k ↦ by
    cases k with | zero => exact le_rfl | succ n => exact (hγ_pos n).le
  have hb'_norm : Summable (fun k ↦ |b' k|) :=
    (summable_nat_add_iff 1).mp (by simpa [b', abs_neg] using hb)
  have hhp : IsHalfPlaneSummable γ' b' 0 :=
    isHalfPlaneSummable_of_nonneg_of_summable_norm hγ'_nn
      (by simpa [Real.norm_eq_abs] using hb'_norm)
  have hγ'_top : Tendsto γ' atTop atTop := by
    rw [tendsto_atTop_atTop] at hγ_top ⊢
    intro B; obtain ⟨N, hN⟩ := hγ_top B
    refine ⟨N + 1, fun k hk ↦ ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    exact hN n (by omega)
  have hzero_Ioo : ∀ t ∈ Set.Ioo 0 ε, realExpLinearSeries γ' b' 0 t = 0 := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have hsumm_exp : Summable (fun n : ℕ ↦ Real.exp (-γ n * t) * b n) := by
      refine (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hb).of_abs
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγ_pos n).le) ht_pos.le))
    have hsplit : realExpLinearSeries γ' b' 0 t =
        realExpLinearSeriesTerm γ' b' 0 0 t + ∑' n, realExpLinearSeriesTerm γ' b' 0 (n + 1) t := by
      rw [realExpLinearSeries_apply]
      exact tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr
        (hhp.summable_realExpLinearSeriesTerm ht_pos))
    have h0_val : realExpLinearSeriesTerm γ' b' 0 0 t = ∑' n : ℕ, b n := by
      simp [realExpLinearSeriesTerm_apply, γ', b']
    have htail_val : (∑' n : ℕ, realExpLinearSeriesTerm γ' b' 0 (n + 1) t) =
        -(∑' n : ℕ, Real.exp (-γ n * t) * b n) := by
      simp [realExpLinearSeriesTerm_apply, γ', b', mul_neg, tsum_neg]
    have hsub : (∑' n : ℕ, b n) - ∑' n : ℕ, Real.exp (-γ n * t) * b n =
        ∑' n : ℕ, b n * (1 - Real.exp (-γ n * t)) := by
      rw [← hb.of_abs.tsum_sub hsumm_exp]
      exact tsum_congr fun n ↦ by ring
    rw [hsplit, h0_val, htail_val, ← sub_eq_add_neg, hsub, ← hH_eq ht_pos.le]
    exact hpt_H t ht
  let S : Finset ℕ := F.image (· + 1)
  have hS : ∀ k : ℕ, k ∈ S ↔ γ' k = μ₀ := fun k ↦ by
    simp only [S, Finset.mem_image]
    constructor
    · rintro ⟨n, hn, rfl⟩; exact (hF n).mp hn
    · intro hgk
      cases k with
      | zero => linarith [hμ₀_pos, (show (0 : ℝ) = μ₀ from hgk)]
      | succ n => exact ⟨n, (hF n).mpr hgk, rfl⟩
  have hfib := hhp.left_fiber_sum_eq_zero_of_tendsto_atTop_of_eqOn_Ioo hγ'_top le_rfl hε
    hzero_Ioo μ₀ S hS
  have hsum_S : ∑ k ∈ S, b' k = -(∑ n ∈ F, b n) := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
    simp [b', Finset.sum_neg_distrib]
  rw [hsum_S, neg_eq_zero] at hfib
  exact hfib

/-- **Exponential Laplace-Asymptotic Fiber Uniqueness**: if `γ : ℕ → ℝ` satisfies `∀ n, 0 < γ n`
and `γ n → +∞`, `∑ ‖a n‖ < ∞`, `ε > 0`, and
`Complex.exp ((ε : ℂ) * (k + 1 : ℂ)) * spectralResolventSeries γ a (k + 1 : ℂ) → 0` as `k → ∞`,
then for every `μ₀ : ℝ` and finite fiber `F` of `{n | γ n = μ₀}`, `∑ n ∈ F, a n = 0`. -/
theorem fiber_sum_eq_zero_of_cexp_mul_spectralResolventSeries_tendsto_zero
    {γ : ℕ → ℝ} {a : ℕ → ℂ} (hγ_pos : ∀ n, 0 < γ n) (hγ_top : Tendsto γ atTop atTop)
    (ha : Summable (fun n ↦ ‖a n‖)) {ε : ℝ} (hε : 0 < ε)
    (htend : Tendsto (fun k : ℕ ↦
      Complex.exp ((ε : ℂ) * (k + 1 : ℂ)) * spectralResolventSeries γ a (k + 1 : ℂ)) atTop (𝓝 0))
    (μ₀ : ℝ) (F : Finset ℕ) (hF : ∀ n, n ∈ F ↔ γ n = μ₀) :
    ∑ n ∈ F, a n = 0 := by
  have hre_sum : Summable (fun n ↦ |(a n).re|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ Complex.abs_re_le_norm (a n)) ha
  have him_sum : Summable (fun n ↦ |(a n).im|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ Complex.abs_im_le_norm (a n)) ha
  have hres_summ : ∀ (k : ℕ),
      Summable (fun n : ℕ ↦ a n * (γ n : ℂ) * ((k + 1 : ℂ) + (γ n : ℂ))⁻¹) := fun k ↦ by
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ha).of_norm
    have hk_nn : 0 ≤ (k + 1 : ℂ).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
    have hre : γ n ≤ ((k + 1 : ℂ) + (γ n : ℂ)).re := by
      simpa only [Complex.add_re, Complex.ofReal_re] using le_add_of_nonneg_left hk_nn
    have hnorm_ge : γ n ≤ ‖(k + 1 : ℂ) + (γ n : ℂ)‖ := hre.trans (Complex.re_le_norm _)
    have hpos : 0 < ‖(k + 1 : ℂ) + (γ n : ℂ)‖ := lt_of_lt_of_le (hγ_pos n) hnorm_ge
    rw [mul_assoc, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hγ_pos n)]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [← div_eq_mul_inv, div_le_one hpos]
    exact hnorm_ge
  have hexp_eq : ∀ k : ℕ,
      Complex.exp ((ε : ℂ) * (k + 1 : ℂ)) = (Real.exp (ε * ((k : ℝ) + 1)) : ℂ) := fun k ↦ by
    rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
  have hre_eq : ∀ k : ℕ,
      (Complex.exp ((ε : ℂ) * (k + 1 : ℂ)) * spectralResolventSeries γ a (k + 1 : ℂ)).re =
        Real.exp (ε * ((k : ℝ) + 1)) *
          ∑' n : ℕ, (a n).re * γ n * (((k : ℝ) + 1) + γ n)⁻¹ := fun k ↦ by
    rw [hexp_eq k, Complex.re_ofReal_mul, spectralResolventSeries_apply,
      ← Complex.reCLM_apply, Complex.reCLM.map_tsum (hres_summ k)]
    congr 1
    refine tsum_congr fun n ↦ ?_
    have hc : ((k + 1 : ℂ) + (γ n : ℂ))⁻¹ = Complex.ofReal (((k : ℝ) + 1 + γ n)⁻¹) := by
      rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_natCast]
    rw [hc, mul_assoc, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_assoc]
  have him_eq : ∀ k : ℕ,
      (Complex.exp ((ε : ℂ) * (k + 1 : ℂ)) * spectralResolventSeries γ a (k + 1 : ℂ)).im =
        Real.exp (ε * ((k : ℝ) + 1)) *
          ∑' n : ℕ, (a n).im * γ n * (((k : ℝ) + 1) + γ n)⁻¹ := fun k ↦ by
    rw [hexp_eq k, Complex.im_ofReal_mul, spectralResolventSeries_apply,
      ← Complex.imCLM_apply, Complex.imCLM.map_tsum (hres_summ k)]
    congr 1
    refine tsum_congr fun n ↦ ?_
    have hc : ((k + 1 : ℂ) + (γ n : ℂ))⁻¹ = Complex.ofReal (((k : ℝ) + 1 + γ n)⁻¹) := by
      rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_natCast]
    rw [hc, mul_assoc, ← Complex.ofReal_mul, Complex.imCLM_apply, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, mul_assoc]
  have hre_tend : Tendsto (fun k : ℕ ↦
      Real.exp (ε * ((k : ℝ) + 1)) * ∑' n : ℕ, (a n).re * γ n * (((k : ℝ) + 1) + γ n)⁻¹)
      atTop (𝓝 0) := by
    simpa only [Complex.zero_re] using ((Complex.continuous_re.tendsto 0).comp htend).congr hre_eq
  have him_tend : Tendsto (fun k : ℕ ↦
      Real.exp (ε * ((k : ℝ) + 1)) * ∑' n : ℕ, (a n).im * γ n * (((k : ℝ) + 1) + γ n)⁻¹)
      atTop (𝓝 0) := by
    simpa only [Complex.zero_im] using ((Complex.continuous_im.tendsto 0).comp htend).congr him_eq
  have hre_zero := fiber_sum_eq_zero_of_exp_mul_realResolvent_tendsto_zero
    hγ_pos hγ_top hre_sum hε hre_tend μ₀ F hF
  have him_zero := fiber_sum_eq_zero_of_exp_mul_realResolvent_tendsto_zero
    hγ_pos hγ_top him_sum hε him_tend μ₀ F hF
  apply Complex.ext
  · simpa only [Complex.re_sum, Complex.zero_re] using hre_zero
  · simpa only [Complex.im_sum, Complex.zero_im] using him_zero

/-- Half-plane `Filter.comap Complex.re atTop` wrapper for
`fiber_sum_eq_zero_of_cexp_mul_spectralResolventSeries_tendsto_zero`. -/
theorem fiber_sum_eq_zero_of_cexp_mul_spectralResolventSeries_tendsto_comap_re
    {γ : ℕ → ℝ} {a : ℕ → ℂ} (hγ_pos : ∀ n, 0 < γ n) (hγ_top : Tendsto γ atTop atTop)
    (ha : Summable (fun n ↦ ‖a n‖)) {ε : ℝ} (hε : 0 < ε)
    (htend : Tendsto (fun s : ℂ ↦
      Complex.exp ((ε : ℂ) * s) * spectralResolventSeries γ a s)
      (Filter.comap Complex.re atTop) (𝓝 0))
    (μ₀ : ℝ) (F : Finset ℕ) (hF : ∀ n, n ∈ F ↔ γ n = μ₀) :
    ∑ n ∈ F, a n = 0 := by
  have hnat : Tendsto (fun k : ℕ ↦ (k + 1 : ℂ)) atTop (Filter.comap Complex.re atTop) := by
    rw [tendsto_comap_iff]
    have hre : (Complex.re ∘ fun k : ℕ ↦ (k + 1 : ℂ)) = fun k : ℕ ↦ (k : ℝ) + 1 := by
      ext k; simp
    rw [hre]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact fiber_sum_eq_zero_of_cexp_mul_spectralResolventSeries_tendsto_zero
    hγ_pos hγ_top ha hε (htend.comp hnat) μ₀ F hF

/-- Sharpness witness for `ε = 0`: `γ n = n + 1`, `a 0 = 1`, `a (n + 1) = 0` gives
`spectralResolventSeries γ a s = (s + 1)⁻¹ → 0` as `Re s → +∞`, yet the `μ₀ = 1` fiber sum is
`1 ≠ 0`. -/
theorem exists_spectralResolventSeries_eps_zero_tendsto_zero_fiber_ne_zero :
    ∃ (γ : ℕ → ℝ) (a : ℕ → ℂ) (μ₀ : ℝ) (F : Finset ℕ),
      (∀ n, 0 < γ n) ∧ Tendsto γ atTop atTop ∧ Summable (fun n ↦ ‖a n‖) ∧
      Tendsto (fun s : ℂ ↦ Complex.exp ((0 : ℂ) * s) * spectralResolventSeries γ a s)
        (Filter.comap Complex.re atTop) (𝓝 0) ∧
      (∀ n, n ∈ F ↔ γ n = μ₀) ∧ ∑ n ∈ F, a n ≠ 0 := by
  let γ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let a : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
  refine ⟨γ, a, 1, {0}, fun n ↦ by dsimp [γ]; positivity, ?_, ?_, ?_, ?_, by simp [a]⟩
  · exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [a, hn]
  · have heval : ∀ s : ℂ, Complex.exp ((0 : ℂ) * s) * spectralResolventSeries γ a s = (s + 1)⁻¹ :=
      fun s ↦ by
        rw [zero_mul, Complex.exp_zero, one_mul, spectralResolventSeries_apply,
          tsum_eq_single 0 (fun n hn ↦ by simp [a, hn])]
        simp [γ, a]
    simp_rw [heval]
    have hnorm : Tendsto (fun s : ℂ ↦ ‖(s + 1)⁻¹‖) (Filter.comap Complex.re atTop) (𝓝 0) := by
      refine squeeze_zero' (g := fun s : ℂ ↦ (s.re + 1)⁻¹)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [preimage_mem_comap (Ici_mem_atTop (0 : ℝ))] with s hs
        have hs_pos : 0 < s.re + 1 := by linarith [Set.mem_Ici.mp hs]
        have hle : s.re + 1 ≤ ‖s + 1‖ := by
          simpa only [Complex.add_re, Complex.one_re] using Complex.re_le_norm (s + 1)
        rw [norm_inv]
        exact inv_anti₀ hs_pos hle
      · exact tendsto_inv_atTop_zero.comp (tendsto_comap.atTop_add tendsto_const_nhds)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  · intro n
    simp only [Finset.mem_singleton, γ]
    constructor
    · rintro rfl; simp
    · intro h
      have hcast : (n : ℝ) = 0 := by linarith
      exact Nat.cast_eq_zero.mp hcast

end ResolventLaplaceFiberUniqueness

end LaplaceTransform
