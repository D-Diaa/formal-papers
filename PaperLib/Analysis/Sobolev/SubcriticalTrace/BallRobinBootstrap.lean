/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SubcriticalTrace.BallRobinMinimizer

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Truncated Moser and Stampacchia Boundary $L^\infty$ Bootstrap on the Unit Ball

Building on `PaperLib.Analysis.Sobolev.SubcriticalTrace.BallRobinMinimizer`, this module proves
that any weak solution `u₁ ∈ W^{1,2}(B_1^{m+1})` (`1 ≤ m`, `0 < lam`, trace-subcritical `q > 1`)
with nonnegative boundary trace `f = ballTraceL2 m u₁` satisfying
`ballRobinForm m lam u₁ φ = ∫_{∂B} f^q (ballTraceL2 m φ) dσ_∂` belongs to `L^r(∂B_1^{m+1})` for all
finite `1 ≤ r < ∞` (`memLp_forall_ballRobin_trace`) and is essentially bounded on `∂B_1^{m+1}`
(`exists_ae_le_ballRobin_minimizer_trace`).

## Main declarations

* `PaperLib.Sobolev.memLp_forall_ballRobin_trace`: finite-exponent boundary `L^r` regularity for
  all `1 ≤ r < ∞` via truncated Moser iteration.
* `PaperLib.Sobolev.exists_ae_le_ballRobin_minimizer_trace`: essential `L^\infty` bound on the
  boundary trace via Stampacchia level-set truncations.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer-Verlag, Berlin, 1983, Chapter 8.
* G. Stampacchia, *Le problème de Dirichlet pour les équations elliptiques du second ordre à
  coefficients discontinus*, Ann. Inst. Fourier (Grenoble) 15 (1965), fasc. 1, 189–258.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace PaperLib.Sobolev

private lemma l2_inner_eq_const_mul_norm_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℝ} (f g h : Lp E 2 μ)
    (hae : ∀ᵐ x ∂μ, ⟪f x, g x⟫_ℝ = c * ⟪h x, h x⟫_ℝ) :
    ⟪f, g⟫_ℝ = c * ‖h‖ ^ 2 := by
  rw [L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  exact integral_congr_ae hae

private lemma l2_const_mul_norm_sq_le_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ} (f g h : Lp ℝ 2 μ)
    (hae : ∀ᵐ y ∂μ, c * (h y * h y) ≤ g y * f y) :
    c * ‖h‖ ^ 2 ≤ ⟪f, g⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae (((Lp.memLp h).integrable_sq.congr ?_).const_mul c)
    (((Lp.memLp f).integrable_mul (Lp.memLp g)).congr ?_) ?_
  · exact ae_of_all _ fun y ↦ by change (h y) ^ 2 = ⟪h y, h y⟫_ℝ; simp [sq]
  · exact ae_of_all _ fun y ↦ by change f y * g y = ⟪f y, g y⟫_ℝ; simp [mul_comm]
  · exact hae.mono fun y hy ↦ by simpa only [RCLike.inner_apply, conj_trivial] using hy

private lemma max_sub_sq_le_mul_self {a k : ℝ} (_hk : 0 ≤ k) :
    1 * (max (a - k) 0 * max (a - k) 0) ≤ max (a - k) 0 * a := by
  rw [one_mul]
  by_cases hgt : k < a
  · rw [max_eq_left (sub_nonneg.mpr hgt.le)]; nlinarith
  · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hgt))]; simp

private lemma le_rpow_half_of_sq_le {a b : ℝ} (h : a ^ 2 ≤ b) :
    a ≤ b ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le h

private lemma rpow_le_mul_rpow_half {x A B r₀ : ℝ}
    (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr₀ : 0 ≤ r₀)
    (h : x ≤ A * B ^ (1 / 2 : ℝ)) :
    x ^ r₀ ≤ A ^ r₀ * B ^ (r₀ / 2) := by
  have h1 := Real.rpow_le_rpow hx h hr₀
  rwa [Real.mul_rpow hA (Real.rpow_nonneg hB _), ← Real.rpow_mul hB,
    show (1 / 2 : ℝ) * r₀ = r₀ / 2 by ring] at h1

private lemma integrable_abs_rpow_of_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (v : Lp ℝ (ENNReal.ofReal r₀) μ) :
    Integrable (fun y ↦ |v y| ^ r₀) μ := by
  have h := (Lp.memLp v).norm_rpow (ENNReal.ofReal_pos.mpr hr₀_pos).ne' ENNReal.ofReal_ne_top
  rw [memLp_one_iff_integrable] at h
  exact h.congr (ae_of_all _ fun y ↦ by
    dsimp only
    rw [Real.norm_eq_abs, ENNReal.toReal_ofReal hr₀_pos.le])

private lemma tr_norm_le_of_coercive_bound {u_n tr_n op_n c_coer Mg A_half : ℝ}
    (hu : 0 ≤ u_n) (hop : 0 ≤ op_n) (hc : 0 < c_coer) (hM : 0 ≤ Mg) (hA : 0 ≤ A_half)
    (htr_le : tr_n ≤ op_n * u_n)
    (hquad : c_coer * u_n ^ 2 ≤ Mg * tr_n * A_half) :
    tr_n ≤ ((op_n + 1) ^ 2 / c_coer * Mg) * A_half := by
  have htr1 : tr_n ≤ (op_n + 1) * u_n := htr_le.trans (by nlinarith)
  by_cases hu0 : u_n = 0
  · subst hu0; have : tr_n ≤ 0 := by linarith
    exact this.trans (by positivity)
  · have hu_pos : 0 < u_n := lt_of_le_of_ne hu (Ne.symm hu0)
    have h1 : c_coer * u_n ^ 2 ≤ Mg * ((op_n + 1) * u_n) * A_half :=
      hquad.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr1 hM) hA)
    have h2 : u_n ≤ ((op_n + 1) / c_coer) * Mg * A_half := by
      have hdiv : u_n ≤ ((op_n + 1) * Mg * A_half) / c_coer := (le_div_iff₀ hc).mpr (by nlinarith)
      exact hdiv.trans_eq (by ring)
    calc tr_n ≤ (op_n + 1) * u_n := htr1
      _ ≤ (op_n + 1) * (((op_n + 1) / c_coer) * Mg * A_half) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((op_n + 1) ^ 2 / c_coer * Mg) * A_half := by ring

private lemma mul_measureReal_rpow_le_norm_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {r₀ d : ℝ} (hr₀_pos : 0 < r₀) (hd : 0 < d) [Fact (1 ≤ ENNReal.ofReal r₀)]
    (h_lp : Lp ℝ (ENNReal.ofReal r₀) μ) {Ah : Set α} (hAh_null : NullMeasurableSet Ah μ)
    (hle : ∀ᵐ y ∂μ, (Ah.indicator (fun _ ↦ d ^ r₀) y) ≤ |h_lp y| ^ r₀) :
    d * (μ.real Ah) ^ (1 / r₀) ≤ ‖h_lp‖ := by
  have hcheb : d ^ r₀ * μ.real Ah ≤ ‖h_lp‖ ^ r₀ := by
    rw [norm_lp_rpow_eq_integral_ofReal hr₀_pos h_lp]
    have h0 := integral_mono_ae ((integrable_const _).indicator₀ hAh_null)
      (integrable_abs_rpow_of_lp hr₀_pos h_lp) hle
    rwa [integral_indicator₀ hAh_null, integral_const, Measure.real_def,
      Measure.restrict_apply_univ, ← Measure.real_def, smul_eq_mul, mul_comm] at h0
  have h1 := Real.rpow_le_rpow (by positivity) hcheb (by positivity : 0 ≤ 1 / r₀)
  rwa [Real.mul_rpow (Real.rpow_nonneg hd.le _) measureReal_nonneg,
    ← Real.rpow_mul hd.le, ← Real.rpow_mul (norm_nonneg _),
    mul_one_div_cancel hr₀_pos.ne', Real.rpow_one, Real.rpow_one] at h1

private lemma integral_mul_lp_indicator_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {r₀ : ℝ} (hr₀_gt2 : 2 < r₀)
    [Fact (1 ≤ ENNReal.ofReal r₀)]
    {g_fn : α → ℝ} (hg_memLp : MemLp g_fn (ENNReal.ofReal (2 * r₀ / (r₀ - 2))) μ)
    (h_lp : Lp ℝ (ENNReal.ofReal r₀) μ) {Ak : Set α} (hAk_null : NullMeasurableSet Ak μ) :
    ∫ y, (g_fn y * h_lp y) * (Ak.indicator (fun _ ↦ (1 : ℝ)) y) ∂μ ≤
      ((eLpNorm g_fn (ENNReal.ofReal (2 * r₀ / (r₀ - 2))) μ).toReal + 1) *
        ‖h_lp‖ * (μ.real Ak) ^ (1 / 2 : ℝ) := by
  let r := 2 * r₀ / (r₀ - 2)
  have hr₀_pos : 0 < r₀ := zero_lt_two.trans hr₀_gt2
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  let Mg := (eLpNorm g_fn (ENNReal.ofReal r) μ).toReal + 1
  have h12 : (ENNReal.ofReal r).HolderTriple (ENNReal.ofReal r₀) 2 := ⟨by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos hr_pos,
      ← ENNReal.ofReal_inv_of_pos hr₀_pos, ← ENNReal.ofReal_inv_of_pos zero_lt_two,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; dsimp [r]
    have hr02 : r₀ - 2 ≠ 0 := by linarith
    field_simp [hr02, hr₀_pos.ne']; ring⟩
  let _ := h12
  have hprod_mem : MemLp (fun y ↦ g_fn y * h_lp y) 2 μ := hg_memLp.fun_mul (Lp.memLp h_lp)
  have hprod_abs : MemLp (fun y ↦ |g_fn y * h_lp y|) 2 μ :=
    hprod_mem.abs.ae_eq (ae_of_all _ fun _ ↦ rfl)
  let ind_Ak : α → ℝ := Ak.indicator fun _ ↦ 1
  have hind_nn : ∀ y, 0 ≤ ind_Ak y := fun y ↦ by
    by_cases hy : y ∈ Ak
    · simp [ind_Ak, Set.indicator_of_mem hy]
    · simp [ind_Ak, Set.indicator_of_notMem hy]
  have hind_mem : MemLp ind_Ak 2 μ :=
    MemLp.of_bound (aestronglyMeasurable_const.indicator₀ hAk_null) 1 (ae_of_all _ fun y ↦ by
      by_cases hy : y ∈ Ak
      · simp [ind_Ak, Set.indicator_of_mem hy]
      · simp [ind_Ak, Set.indicator_of_notMem hy])
  have hhold1 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (ae_of_all _ fun y ↦ abs_nonneg (g_fn y * h_lp y))
    (ae_of_all _ hind_nn)
    (by rwa [ENNReal.ofReal_ofNat])
    (by rwa [ENNReal.ofReal_ofNat])
  have hle_abs : ∫ y, (g_fn y * h_lp y) * ind_Ak y ∂μ ≤
      ∫ y, |g_fn y * h_lp y| * ind_Ak y ∂μ :=
    integral_mono (hprod_mem.integrable_mul hind_mem) (hprod_abs.integrable_mul hind_mem)
      fun y ↦ mul_le_mul_of_nonneg_right (le_abs_self _) (hind_nn y)
  have heLp_prod : (∫ y, |g_fn y * h_lp y| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ Mg * ‖h_lp‖ := by
    have hp_eq : (∫ y, |g_fn y * h_lp y| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
        (eLpNorm (fun y ↦ g_fn y * h_lp y) 2 μ).toReal := by
      rw [hprod_mem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat, one_div, Real.norm_eq_abs]
      exact (ENNReal.toReal_ofReal
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)).symm
    rw [hp_eq]
    have hh2 : eLpNorm (fun y ↦ g_fn y * h_lp y) 2 μ ≤
        eLpNorm g_fn (ENNReal.ofReal r) μ * eLpNorm h_lp (ENNReal.ofReal r₀) μ :=
      eLpNorm_smul_le_mul_eLpNorm hg_memLp.aestronglyMeasurable (Lp.aestronglyMeasurable h_lp)
    have hfin : eLpNorm g_fn (ENNReal.ofReal r) μ * eLpNorm h_lp (ENNReal.ofReal r₀) μ ≠
        (∞ : ℝ≥0∞) :=
      ENNReal.mul_ne_top hg_memLp.eLpNorm_lt_top.ne (Lp.eLpNorm_ne_top _)
    have htoR := ENNReal.toReal_mono hfin hh2
    rw [ENNReal.toReal_mul, ← Lp.norm_def] at htoR
    exact htoR.trans (by dsimp [Mg]; nlinarith [norm_nonneg h_lp])
  have heLp_ind : (∫ y, (ind_Ak y) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = (μ.real Ak) ^ (1 / 2 : ℝ) := by
    have hind_sq : (fun y ↦ (ind_Ak y) ^ (2 : ℝ)) = ind_Ak := funext fun y ↦ by
      by_cases hy : y ∈ Ak
      · simp [ind_Ak, Set.indicator_of_mem hy]
      · simp [ind_Ak, Set.indicator_of_notMem hy]
    rw [hind_sq]
    have h0 := integral_indicator₀ hAk_null (μ := μ) (f := fun _ ↦ (1 : ℝ))
    have hint_ind : ∫ y, ind_Ak y ∂μ = μ.real Ak := by simpa [ind_Ak, Measure.real_def] using h0
    rw [hint_ind]
  exact hle_abs.trans (hhold1.trans (by
    rw [heLp_ind]
    exact mul_le_mul_of_nonneg_right heLp_prod (Real.rpow_nonneg measureReal_nonneg _)))

private lemma fact_one_le_ballMarginExp {m : ℕ} {q : ℝ} (hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) :
    Fact (1 ≤ ENNReal.ofReal (ballMarginExp m q)) :=
  ⟨by
    have hr := lt_ballMarginExp hq1 hq2
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩

@[irreducible] private def ballMarginTraceL {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (ballMarginExp m q))] (hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) :
    W1p volume (unitBallOpen m) 2 →L[ℝ]
      Lp ℝ (ENNReal.ofReal (ballMarginExp m q)) (ballSurfMeas m) :=
  euclideanSubcriticalFrontierTraceL (isBoundedLipschitzDomain_unitBall m)
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
    (subcritical_ballMarginExp hm hq1 hq2)

private lemma ballMarginTraceL_ae {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (ballMarginExp m q))] (hq1 : 1 < q)
    (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ))
    (w : W1p volume (unitBallOpen m) 2) :
    ballMarginTraceL hm hq1 hq2 w =ᵐ[ballSurfMeas m] ballTraceL2 m w := by
  unfold ballMarginTraceL
  rw [ballTraceL2_def]
  exact euclideanSubcriticalFrontierTraceL_ae_eq_frontierTraceLp
    (isBoundedLipschitzDomain_unitBall m) (by norm_num) ENNReal.ofNat_ne_top
    ENNReal.ofReal_ne_top (subcritical_ballMarginExp hm hq1 hq2) w

private def moserClamp (M τ : ℝ) : ℝ := min (max τ 0) M

private lemma moserClamp_nonneg {M : ℝ} (hM : 0 ≤ M) (τ : ℝ) : 0 ≤ moserClamp M τ :=
  le_min (le_max_right _ _) hM

private lemma moserClamp_le_M (M τ : ℝ) : moserClamp M τ ≤ M := min_le_right _ _

private lemma continuous_moserClamp (M : ℝ) : Continuous (moserClamp M) :=
  (continuous_id.max continuous_const).min continuous_const

private def moserPowerTest (r M t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, r * (moserClamp M τ) ^ (r - 1)

private lemma hasDerivAt_moserPowerTest {r M : ℝ} (hr : 1 < r) (t : ℝ) :
    HasDerivAt (moserPowerTest r M) (r * (moserClamp M t) ^ (r - 1)) t := by
  have hcont : Continuous (fun τ : ℝ ↦ r * (moserClamp M τ) ^ (r - 1)) :=
    continuous_const.mul ((continuous_moserClamp M).rpow_const fun _ ↦ Or.inr (by linarith))
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private lemma deriv_moserPowerTest {r M : ℝ} (hr : 1 < r) :
    deriv (moserPowerTest r M) = fun t ↦ r * (moserClamp M t) ^ (r - 1) :=
  funext fun t ↦ (hasDerivAt_moserPowerTest hr t).deriv

private lemma contDiff_moserPowerTest {r M : ℝ} (hr : 1 < r) :
    ContDiff ℝ 1 (moserPowerTest r M) := by
  rw [contDiff_one_iff_deriv, deriv_moserPowerTest hr]
  exact ⟨fun t ↦ (hasDerivAt_moserPowerTest hr t).differentiableAt,
    continuous_const.mul ((continuous_moserClamp M).rpow_const fun _ ↦ Or.inr (by linarith))⟩

private lemma nnnorm_deriv_moserPowerTest_le {r M : ℝ} (hr : 1 < r) (hM : 0 < M) (t : ℝ) :
    ‖deriv (moserPowerTest r M) t‖₊ ≤ (r * M ^ (r - 1)).toNNReal := by
  rw [deriv_moserPowerTest hr, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.coe_toNNReal _ (by positivity), Real.norm_of_nonneg
      (mul_nonneg (by linarith) (Real.rpow_nonneg (moserClamp_nonneg hM.le t) _))]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (moserClamp_nonneg hM.le t) (moserClamp_le_M M t) (by linarith))
    (by linarith)

private lemma moserPowerTest_zero (r M : ℝ) : moserPowerTest r M 0 = 0 :=
  intervalIntegral.integral_same

private lemma moserPowerTest_nonneg {r M : ℝ} (hr : 1 < r) (hM : 0 ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ moserPowerTest r M t :=
  intervalIntegral.integral_nonneg ht fun τ _ ↦
    mul_nonneg (by linarith) (Real.rpow_nonneg (moserClamp_nonneg hM τ) _)

private lemma moserPowerTest_eq_rpow_of_le {r M : ℝ} (hr : 1 < r) {t : ℝ}
    (ht0 : 0 ≤ t) (htM : t ≤ M) :
    moserPowerTest r M t = t ^ r := by
  have hcongr : moserPowerTest r M t = ∫ τ in (0 : ℝ)..t, r * τ ^ (r - 1) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht0] at hτ
    have hcl : moserClamp M τ = τ := by
      simp [moserClamp, max_eq_left hτ.1, min_eq_left (hτ.2.trans htM)]
    rw [hcl]
  have hcont_pow : Continuous (fun τ : ℝ ↦ r * τ ^ (r - 1)) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ Real.hasDerivAt_rpow_const (p := r) (by
      rw [Set.uIcc_of_le ht0] at hτ
      rcases eq_or_lt_of_le hτ.1 with rfl | hpos
      · exact Or.inr (by linarith)
      · exact Or.inl hpos.ne'))
    (hcont_pow.intervalIntegrable 0 t),
    Real.zero_rpow (by linarith), sub_zero]

private lemma moserPowerTest_eq_linear_of_ge {r M : ℝ} (hr : 1 < r) (hM : 0 ≤ M) {t : ℝ}
    (htM : M ≤ t) :
    moserPowerTest r M t = M ^ r + r * M ^ (r - 1) * (t - M) := by
  have hcont : Continuous (fun τ : ℝ ↦ r * (moserClamp M τ) ^ (r - 1)) :=
    continuous_const.mul ((continuous_moserClamp M).rpow_const fun _ ↦ Or.inr (by linarith))
  rw [moserPowerTest, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 M) (hcont.intervalIntegrable M t)]
  have h1 : (∫ τ in (0 : ℝ)..M, r * (moserClamp M τ) ^ (r - 1)) = M ^ r :=
    moserPowerTest_eq_rpow_of_le hr hM le_rfl
  have h2 : (∫ τ in M..t, r * (moserClamp M τ) ^ (r - 1)) = r * M ^ (r - 1) * (t - M) := by
    have hc : (∫ τ in M..t, r * (moserClamp M τ) ^ (r - 1)) =
        ∫ _τ in M..t, r * M ^ (r - 1) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le htM] at hτ
      have hcl : moserClamp M τ = M := by
        simp [moserClamp, max_eq_left (hM.trans hτ.1), min_eq_right hτ.1]
      rw [hcl]
    rw [hc, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [h1, h2]

private lemma moserPowerTest_le_rpow {r M : ℝ} (hr : 1 < r) (hM : 0 ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    moserPowerTest r M t ≤ t ^ r := by
  have hcont1 : Continuous (fun τ : ℝ ↦ r * (moserClamp M τ) ^ (r - 1)) :=
    continuous_const.mul ((continuous_moserClamp M).rpow_const fun _ ↦ Or.inr (by linarith))
  have hcont2 : Continuous (fun τ : ℝ ↦ r * τ ^ (r - 1)) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
  have hle : moserPowerTest r M t ≤ ∫ τ in (0 : ℝ)..t, r * τ ^ (r - 1) := by
    refine intervalIntegral.integral_mono_on ht (hcont1.intervalIntegrable 0 t)
      (hcont2.intervalIntegrable 0 t) fun τ hτ ↦ ?_
    have hcl_le : moserClamp M τ ≤ τ := by
      dsimp [moserClamp]; exact (min_le_left _ _).trans (max_eq_left hτ.1).le
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (moserClamp_nonneg hM τ) hcl_le (by linarith)) (by linarith)
  have heval : (∫ τ in (0 : ℝ)..t, r * τ ^ (r - 1)) = t ^ r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ Real.hasDerivAt_rpow_const (p := r) (by
        rw [Set.uIcc_of_le ht] at hτ
        rcases eq_or_lt_of_le hτ.1 with rfl | hpos
        · exact Or.inr (by linarith)
        · exact Or.inl hpos.ne'))
      (hcont2.intervalIntegrable 0 t), Real.zero_rpow (by linarith), sub_zero]
  exact hle.trans_eq heval

private lemma moser_boundary_robin_ineq {s M : ℝ} (hs : 1 < s) (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    (2 * s - 1) / s ^ 2 * (moserPowerTest s M t) ^ 2 ≤ t * moserPowerTest (2 * s - 1) M t := by
  have h2s1 : 1 < 2 * s - 1 := by linarith
  have hs_pos : 0 < s := zero_lt_one.trans hs
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hs_pos)]
  rcases le_or_gt t M with htM | hMt
  · rw [moserPowerTest_eq_rpow_of_le hs ht htM, moserPowerTest_eq_rpow_of_le h2s1 ht htM]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Real.zero_rpow hs_pos.ne']
    · have h1 : (t ^ s) ^ 2 = t ^ (2 * s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; push_cast; ring_nf
      have h2 : t * t ^ (2 * s - 1) = t ^ (2 * s) := by
        rw [← Real.rpow_one_add' ht_pos.le (by linarith)]
        congr 1; ring
      rw [h1, h2]
      have hts_nn : 0 ≤ t ^ (2 * s) := Real.rpow_nonneg ht_pos.le _
      nlinarith [sq_nonneg (s - 1)]
  · rw [moserPowerTest_eq_linear_of_ge hs hM.le hMt.le,
      moserPowerTest_eq_linear_of_ge h2s1 hM.le hMt.le]
    let h := t - M
    have hh : 0 ≤ h := sub_nonneg.mpr hMt.le
    have ht_eq : t = M + h := by dsimp [h]; ring
    have hM1 : M ^ s = M ^ (s - 1) * M := by
      rw [← Real.rpow_add_one hM.ne', sub_add_cancel]
    have hM2 : M ^ (2 * s - 1) = (M ^ (s - 1)) ^ 2 * M := by
      have hp1 : (M ^ (s - 1)) ^ 2 = M ^ (2 * s - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; push_cast; ring_nf
      rw [hp1, ← Real.rpow_add_one hM.ne']
      congr 1; ring
    have hA_pos : 0 < M ^ (s - 1) := Real.rpow_pos_of_pos hM _
    let A := M ^ (s - 1)
    rw [ht_eq, hM1, hM2]
    have hid : (M + h) * (A ^ 2 * M + (2 * s - 1) * M ^ (2 * s - 1 - 1) * h) * s ^ 2 -
        (2 * s - 1) * (A * M + s * A * h) ^ 2 =
        A ^ 2 * M * (s - 1) ^ 2 * (M + 2 * s * h) := by
      have hp2 : M ^ (2 * s - 1 - 1) = A ^ 2 := by
        dsimp [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; congr 1; ring
      rw [hp2]; ring
    have hnn : 0 ≤ A ^ 2 * M * (s - 1) ^ 2 * (M + 2 * s * h) := by positivity
    linarith

private lemma rpow_mul_moserPowerTest_le_abs_rpow {a q s M pk : ℝ}
    (hq : 1 < q) (hs : 1 < s) (hM : 0 < M) (ha : 0 ≤ a) (hpk : q + (2 * s - 1) = pk) :
    a ^ q * moserPowerTest (2 * s - 1) M a ≤ |a| ^ pk := by
  have h2s1 : 1 < 2 * s - 1 := by linarith
  rw [abs_of_nonneg ha, ← hpk, Real.rpow_add' ha (by linarith)]
  exact mul_le_mul_of_nonneg_left (moserPowerTest_le_rpow h2s1 hM.le ha)
    (Real.rpow_nonneg ha _)

private lemma norm_sq_le_of_moser_coercive {w_n s c_coer B_w I_pk : ℝ}
    (hs : 1 < s) (hc : 0 < c_coer)
    (hc_w : c_coer * w_n * w_n ≤ B_w)
    (hB_w : ((2 * s - 1) / s ^ 2) * B_w ≤ I_pk) :
    w_n ^ 2 ≤ s ^ 2 / ((2 * s - 1) * c_coer) * I_pk := by
  have h2s1 : 0 < 2 * s - 1 := by linarith
  have hs_ne : s ≠ 0 := (zero_lt_one.trans hs).ne'
  have hcW : c_coer * w_n ^ 2 ≤ B_w := by linarith [hc_w, sq w_n]
  have h2 := (mul_le_mul_of_nonneg_left hcW (by positivity)).trans hB_w
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
  have hid_mul : ((2 * s - 1) / s ^ 2) * (c_coer * w_n ^ 2) * s ^ 2 =
      (2 * s - 1) * c_coer * w_n ^ 2 := by field_simp [hs_ne]
  rw [hid_mul] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀' (mul_pos h2s1 hc)]
  exact h3.trans_eq (mul_comm _ _)

private lemma mul_robin_self_le {c gW bW guφ buφ lam : ℝ}
    (hlam : 0 ≤ lam) (hg : guφ = c * gW) (hb : c * bW ≤ buφ) :
    c * (gW + lam * bW) ≤ guφ + lam * buφ := by
  have h1 : c * (gW + lam * bW) = c * gW + lam * (c * bW) := by ring
  linarith [mul_le_mul_of_nonneg_left hb hlam]

private lemma exists_moser_step_lintegral_bound {m : ℕ} (hm : 1 ≤ m) {q lam : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (ballMarginExp m q))]
    (hq1 : 1 < q) (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) (hlam : 0 < lam)
    {u₁ : W1p volume (unitBallOpen m) 2}
    (hf_nn : ∀ᵐ y ∂ballSurfMeas m, 0 ≤ ballTraceL2 m u₁ y)
    (hel : ∀ φ : W1p volume (unitBallOpen m) 2,
      ballRobinForm m lam u₁ φ =
        ∫ y, (ballTraceL2 m u₁ y) ^ q * (ballTraceL2 m φ y) ∂ballSurfMeas m)
    {pk : ℝ} (hpk : q + 1 < pk)
    (hmem : MemLp (ballTraceL2 m u₁) (ENNReal.ofReal pk) (ballSurfMeas m)) :
    ∃ C_unif : ℝ, ∀ n : ℕ,
      ∫⁻ y, ENNReal.ofReal
          ((moserPowerTest ((pk - (q - 1)) / 2) (n + 1 : ℝ) (ballTraceL2 m u₁ y)) ^
            ballMarginExp m q) ∂ballSurfMeas m ≤
        ENNReal.ofReal C_unif := by
  let r₀ := ballMarginExp m q
  have hr₀_gt : q + 1 < r₀ := lt_ballMarginExp hq1 hq2
  have hr₀_gt2 : 2 < r₀ := by linarith
  let Tr₀ := ballMarginTraceL hm hq1 hq2
  have hTr₀_ae := ballMarginTraceL_ae hm hq1 hq2
  let s := (pk - (q - 1)) / 2
  have hs : 1 < s := by dsimp [s]; linarith
  have h2s1 : 1 < 2 * s - 1 := by linarith
  have hpk_pos : 0 < pk := by linarith
  have _ : Fact (1 ≤ ENNReal.ofReal pk) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hf_int_pk : Integrable (fun y ↦ |ballTraceL2 m u₁ y| ^ pk) (ballSurfMeas m) :=
    (integrable_abs_rpow_of_lp hpk_pos (hmem.toLp _)).congr
      (hmem.coeFn_toLp.mono fun y hy ↦ congrArg (fun t : ℝ ↦ |t| ^ pk) hy)
  refine Exists.elim (isCoercive_ballRobinForm m hlam) fun c_coer hc_pair ↦ ?_
  have hc_pos := hc_pair.1
  have hc_bound := hc_pair.2
  let I_pk := ∫ y, |ballTraceL2 m u₁ y| ^ pk ∂ballSurfMeas m
  have hI_nn : 0 ≤ I_pk := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨(‖Tr₀‖ + 1) ^ r₀ * (s ^ 2 / ((2 * s - 1) * c_coer) * I_pk) ^ (r₀ / 2), fun n ↦ ?_⟩
  let M : ℝ := (n : ℝ) + 1
  have hM : 0 < M := by positivity
  let φ_M := W1p.contDiffComp ENNReal.ofNat_ne_top (contDiff_moserPowerTest h2s1)
    (nnnorm_deriv_moserPowerTest_le h2s1 hM) (moserPowerTest_zero (2 * s - 1) M) u₁
  let W_M := W1p.contDiffComp ENNReal.ofNat_ne_top (contDiff_moserPowerTest hs)
    (nnnorm_deriv_moserPowerTest_le hs hM) (moserPowerTest_zero s M) u₁
  have htr_φ : ⇑(ballTraceL2 m φ_M) =ᵐ[ballSurfMeas m]
      fun y ↦ moserPowerTest (2 * s - 1) M (ballTraceL2 m u₁ y) :=
    ballTraceL2_comp_ae (lipschitzWith_of_nnNorm_deriv_le
        ((contDiff_moserPowerTest h2s1).differentiable (by norm_num))
        (nnnorm_deriv_moserPowerTest_le h2s1 hM))
      (moserPowerTest_zero (2 * s - 1) M) _
      (continuous_contDiffComp (contDiff_moserPowerTest h2s1)
        (nnnorm_deriv_moserPowerTest_le h2s1 hM) _)
      (W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top _ _ _) u₁
  have htr_W : ⇑(ballTraceL2 m W_M) =ᵐ[ballSurfMeas m]
      fun y ↦ moserPowerTest s M (ballTraceL2 m u₁ y) :=
    ballTraceL2_comp_ae (lipschitzWith_of_nnNorm_deriv_le
        ((contDiff_moserPowerTest hs).differentiable (by norm_num))
        (nnnorm_deriv_moserPowerTest_le hs hM))
      (moserPowerTest_zero s M) _
      (continuous_contDiffComp (contDiff_moserPowerTest hs)
        (nnnorm_deriv_moserPowerTest_le hs hM) _)
      (W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top _ _ _) u₁
  have hgrad_eq : ⟪W1p.gradient u₁, W1p.gradient φ_M⟫_ℝ =
      ((2 * s - 1) / s ^ 2) * ‖W1p.gradient W_M‖ ^ 2 := by
    refine l2_inner_eq_const_mul_norm_sq (W1p.gradient u₁) (W1p.gradient φ_M)
      (W1p.gradient W_M) ?_
    filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top
        (contDiff_moserPowerTest h2s1) (nnnorm_deriv_moserPowerTest_le h2s1 hM)
        (moserPowerTest_zero (2 * s - 1) M) u₁,
      W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top
        (contDiff_moserPowerTest hs) (nnnorm_deriv_moserPowerTest_le hs hM)
        (moserPowerTest_zero s M) u₁] with x hgφ hgW
    rw [hgφ, hgW, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      deriv_moserPowerTest h2s1, deriv_moserPowerTest hs]
    let c_x := moserClamp M (W1p.value u₁ x)
    have hc_nn : 0 ≤ c_x := moserClamp_nonneg hM.le _
    have hrp : c_x ^ (s - 1) * c_x ^ (s - 1) = c_x ^ (2 * s - 2) := by
      rw [← Real.rpow_add' hc_nn (by linarith)]; congr 1; ring
    have hs_ne : s ≠ 0 := (zero_lt_one.trans hs).ne'
    calc (2 * s - 1) * c_x ^ (2 * s - 1 - 1) * ⟪W1p.gradient u₁ x, W1p.gradient u₁ x⟫_ℝ
        = (2 * s - 1) * c_x ^ (2 * s - 2) * ⟪W1p.gradient u₁ x, W1p.gradient u₁ x⟫_ℝ := by
          ring_nf
      _ = ((2 * s - 1) / s ^ 2) * (s * c_x ^ (s - 1) *
            (s * c_x ^ (s - 1) * ⟪W1p.gradient u₁ x, W1p.gradient u₁ x⟫_ℝ)) := by
          rw [← hrp]; field_simp [hs_ne]
  have hbd_le : ((2 * s - 1) / s ^ 2) * ‖ballTraceL2 m W_M‖ ^ 2 ≤
      ⟪ballTraceL2 m u₁, ballTraceL2 m φ_M⟫_ℝ := by
    refine l2_const_mul_norm_sq_le_inner (ballTraceL2 m u₁) (ballTraceL2 m φ_M)
      (ballTraceL2 m W_M) ?_
    filter_upwards [hf_nn, htr_φ, htr_W] with y hy_nn hyφ hyW
    have hmbi : ((2 * s - 1) / s ^ 2) * (moserPowerTest s M (ballTraceL2 m u₁ y) *
        moserPowerTest s M (ballTraceL2 m u₁ y)) ≤
        moserPowerTest (2 * s - 1) M (ballTraceL2 m u₁ y) * ballTraceL2 m u₁ y := by
      linarith [moser_boundary_robin_ineq hs hM hy_nn,
        sq (moserPowerTest s M (ballTraceL2 m u₁ y))]
    exact (congrArg (((2 * s - 1) / s ^ 2) * ·) (congrArg₂ (· * ·) hyW hyW)).trans_le
      (hmbi.trans_eq (congrArg (· * ballTraceL2 m u₁ y) hyφ.symm))
  have hrhs_le : ballRobinForm m lam u₁ φ_M ≤ I_pk := by
    rw [hel φ_M]
    refine integral_mono_of_nonneg ?_ hf_int_pk ?_
    · filter_upwards [hf_nn, htr_φ] with y hy_nn hyφ
      exact le_of_le_of_eq
        (mul_nonneg (Real.rpow_nonneg hy_nn _) (moserPowerTest_nonneg h2s1 hM.le hy_nn))
        (congrArg ((ballTraceL2 m u₁ y) ^ q * ·) hyφ.symm)
    · filter_upwards [hf_nn, htr_φ] with y hy_nn hyφ
      exact (congrArg ((ballTraceL2 m u₁ y) ^ q * ·) hyφ).trans_le
        (rpow_mul_moserPowerTest_le_abs_rpow hq1 hs hM hy_nn (by dsimp [s]; ring))
  have hB_W : ((2 * s - 1) / s ^ 2) * ballRobinForm m lam W_M W_M ≤ I_pk :=
    (congrArg (((2 * s - 1) / s ^ 2) * ·) (ballRobinForm_self m lam W_M)).trans_le
      ((mul_robin_self_le hlam.le hgrad_eq hbd_le).trans
        ((ballRobinForm_apply m lam u₁ φ_M).symm.trans_le hrhs_le))
  have hnorm_W_sq : ‖W_M‖ ^ 2 ≤ s ^ 2 / ((2 * s - 1) * c_coer) * I_pk :=
    norm_sq_le_of_moser_coercive hs hc_pos (hc_bound W_M) hB_W
  have hnorm_W : ‖W_M‖ ≤ (s ^ 2 / ((2 * s - 1) * c_coer) * I_pk) ^ (1 / 2 : ℝ) :=
    le_rpow_half_of_sq_le hnorm_W_sq
  have hTr_norm : ‖Tr₀ W_M‖ ≤ (‖Tr₀‖ + 1) *
      (s ^ 2 / ((2 * s - 1) * c_coer) * I_pk) ^ (1 / 2 : ℝ) :=
    (Tr₀.le_opNorm W_M).trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg W_M)).trans
      (mul_le_mul_of_nonneg_left hnorm_W (by positivity)))
  have hTr_pow : ∫ y, |Tr₀ W_M y| ^ r₀ ∂ballSurfMeas m ≤
      (‖Tr₀‖ + 1) ^ r₀ * (s ^ 2 / ((2 * s - 1) * c_coer) * I_pk) ^ (r₀ / 2) :=
    (norm_lp_rpow_eq_integral_ofReal (zero_lt_two.trans hr₀_gt2) (Tr₀ W_M)).symm.trans_le
      (rpow_le_mul_rpow_half (norm_nonneg _) (by positivity) (by positivity)
        (zero_lt_two.trans hr₀_gt2).le hTr_norm)
  have hlint_eq : ∫⁻ y, ENNReal.ofReal ((moserPowerTest s M (ballTraceL2 m u₁ y)) ^ r₀)
        ∂ballSurfMeas m =
      ENNReal.ofReal (∫ y, |Tr₀ W_M y| ^ r₀ ∂ballSurfMeas m) := by
    have hint_r0 : Integrable (fun y ↦ |Tr₀ W_M y| ^ r₀) (ballSurfMeas m) :=
      integrable_abs_rpow_of_lp (zero_lt_two.trans hr₀_gt2) (Tr₀ W_M)
    refine (lintegral_congr_ae ?_).trans
      (ofReal_integral_eq_lintegral_ofReal hint_r0
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
    filter_upwards [hTr₀_ae W_M, htr_W, hf_nn] with y hy1 hy2 hy_nn
    exact congrArg ENNReal.ofReal (congrArg (· ^ r₀)
      ((abs_of_nonneg (moserPowerTest_nonneg hs hM.le hy_nn)).symm.trans
        (congrArg abs (hy2.symm.trans hy1.symm))))
  rw [hlint_eq]
  exact ENNReal.ofReal_le_ofReal hTr_pow

private lemma memLp_of_moserPowerTest_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f_lp : Lp ℝ 2 μ) {r₀ s C_unif p_next : ℝ}
    (hr₀_gt2 : 2 < r₀) (hs : 1 < s) (hp_next_eq : p_next = s * r₀)
    (hf_nn : ∀ᵐ y ∂μ, 0 ≤ f_lp y)
    (hunif : ∀ n : ℕ,
      ∫⁻ y, ENNReal.ofReal ((moserPowerTest s (n + 1 : ℝ) (f_lp y)) ^ r₀) ∂μ ≤
        ENNReal.ofReal C_unif) :
    MemLp f_lp (ENNReal.ofReal p_next) μ := by
  have hp_next_pos : 0 < p_next := by
    rw [hp_next_eq]; exact mul_pos (zero_lt_one.trans hs) (zero_lt_two.trans hr₀_gt2)
  have hmono_M : ∀ y, f_lp y ≥ 0 →
      Monotone (fun n : ℕ ↦ ENNReal.ofReal ((moserPowerTest s (n + 1 : ℝ) (f_lp y)) ^ r₀)) :=
    fun y hy_nn i j hij ↦ by
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
        (moserPowerTest_nonneg hs (by positivity) hy_nn) ?_ (zero_lt_two.trans hr₀_gt2).le)
      refine intervalIntegral.integral_mono_on hy_nn
        ((continuous_const.mul ((continuous_moserClamp _).rpow_const
          fun _ ↦ Or.inr (by linarith))).intervalIntegrable 0 _)
        ((continuous_const.mul ((continuous_moserClamp _).rpow_const
          fun _ ↦ Or.inr (by linarith))).intervalIntegrable 0 _) fun τ _ ↦ ?_
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (moserClamp_nonneg (by positivity) τ) ?_ (by linarith)) (by linarith)
      dsimp [moserClamp]
      exact min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hsup_eq : ∀ᵐ y ∂μ,
      (⨆ n : ℕ, ENNReal.ofReal ((moserPowerTest s (n + 1 : ℝ) (f_lp y)) ^ r₀)) =
        ENNReal.ofReal (|f_lp y| ^ p_next) := by
    filter_upwards [hf_nn] with y hy_nn
    obtain ⟨N, hN⟩ := exists_nat_ge (f_lp y)
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonneg hy_nn, hp_next_eq, Real.rpow_mul hy_nn]
      exact Real.rpow_le_rpow (moserPowerTest_nonneg hs (by positivity) hy_nn)
        (moserPowerTest_le_rpow hs (by positivity) hy_nn) (zero_lt_two.trans hr₀_gt2).le
    · refine le_iSup_of_le N ?_
      rw [moserPowerTest_eq_rpow_of_le hs hy_nn (hN.trans (by linarith)), abs_of_nonneg hy_nn,
        hp_next_eq, Real.rpow_mul hy_nn]
  have hlint_fin : ∫⁻ y, ENNReal.ofReal (|f_lp y| ^ p_next) ∂μ < (∞ : ℝ≥0∞) := by
    rw [← lintegral_congr_ae hsup_eq]
    have hmeas_n : ∀ n : ℕ, AEMeasurable (fun y ↦
        ENNReal.ofReal ((moserPowerTest s (n + 1 : ℝ) (f_lp y)) ^ r₀)) μ := fun n ↦
      ((((contDiff_moserPowerTest (M := (n + 1 : ℝ)) hs).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _)).aemeasurable.pow_const r₀).ennreal_ofReal)
    have hae_mono : ∀ᵐ y ∂μ, Monotone (fun n : ℕ ↦
        ENNReal.ofReal ((moserPowerTest s (n + 1 : ℝ) (f_lp y)) ^ r₀)) :=
      hf_nn.mono fun y hy ↦ hmono_M y hy
    rw [lintegral_iSup' hmeas_n hae_mono]
    exact (iSup_le hunif).trans_lt ENNReal.ofReal_lt_top
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hp_next_pos).ne' ENNReal.ofReal_ne_top
    (Lp.aestronglyMeasurable f_lp), ENNReal.toReal_ofReal hp_next_pos.le]
  refine (lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans_lt hlint_fin
  rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_next_pos.le]

private lemma moser_step_memLp {m : ℕ} (hm : 1 ≤ m) {q lam : ℝ}
    (hq1 : 1 < q) (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) (hlam : 0 < lam)
    {u₁ : W1p volume (unitBallOpen m) 2}
    (hf_nn : ∀ᵐ y ∂ballSurfMeas m, 0 ≤ ballTraceL2 m u₁ y)
    (hel : ∀ φ : W1p volume (unitBallOpen m) 2,
      ballRobinForm m lam u₁ φ =
        ∫ y, (ballTraceL2 m u₁ y) ^ q * (ballTraceL2 m φ y) ∂ballSurfMeas m)
    {pk : ℝ} (hpk : q + 1 < pk)
    (hmem : MemLp (ballTraceL2 m u₁) (ENNReal.ofReal pk) (ballSurfMeas m)) :
    MemLp (ballTraceL2 m u₁)
      (ENNReal.ofReal (ballMarginExp m q / 2 * (pk - (q - 1)))) (ballSurfMeas m) := by
  have _ : Fact (1 ≤ ENNReal.ofReal (ballMarginExp m q)) := fact_one_le_ballMarginExp hq1 hq2
  have hr₀_gt : q + 1 < ballMarginExp m q := lt_ballMarginExp hq1 hq2
  refine Exists.elim (exists_moser_step_lintegral_bound hm hq1 hq2 hlam hf_nn hel hpk hmem)
    fun C_unif hunif ↦ memLp_of_moserPowerTest_lintegral_le (ballTraceL2 m u₁)
      (by linarith) (by linarith) (by ring) hf_nn hunif

/-- **Truncated Moser iteration**: the boundary trace `ballTraceL2 m u₁` belongs to
`L^r(∂B_1^{m+1})` for every finite exponent `1 ≤ r < ∞`. -/
theorem memLp_forall_ballRobin_trace {m : ℕ} (hm : 1 ≤ m) {q lam : ℝ}
    (hq1 : 1 < q) (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) (hlam : 0 < lam)
    {u₁ : W1p volume (unitBallOpen m) 2}
    (hf_nn : ∀ᵐ y ∂ballSurfMeas m, 0 ≤ ballTraceL2 m u₁ y)
    (hel : ∀ φ : W1p volume (unitBallOpen m) 2,
      ballRobinForm m lam u₁ φ =
        ∫ y, (ballTraceL2 m u₁ y) ^ q * (ballTraceL2 m φ y) ∂ballSurfMeas m)
    {r : ℝ} (_hr : 1 ≤ r) :
    MemLp (ballTraceL2 m u₁) (ENNReal.ofReal r) (ballSurfMeas m) := by
  have _ := isFiniteMeasure_ballSurfMeas m
  have _ : Fact (1 ≤ ENNReal.ofReal (ballMarginExp m q)) := fact_one_le_ballMarginExp hq1 hq2
  let r₀ := ballMarginExp m q
  have hr₀_gt : q + 1 < r₀ := lt_ballMarginExp hq1 hq2
  have hp0_mem : MemLp (ballTraceL2 m u₁) (ENNReal.ofReal r₀) (ballSurfMeas m) :=
    (Lp.memLp (ballMarginTraceL hm hq1 hq2 u₁)).ae_eq (ballMarginTraceL_ae hm hq1 hq2 u₁)
  let seqP : ℕ → ℝ := Nat.rec r₀ fun _ prev ↦ (r₀ / 2) * (prev - (q - 1))
  let δ := (r₀ / 2) * (r₀ - (q + 1))
  have hδ_pos : 0 < δ := mul_pos (by linarith) (by linarith)
  have hseq_props : ∀ k : ℕ, r₀ + (k : ℝ) * δ ≤ seqP k ∧ MemLp (ballTraceL2 m u₁)
      (ENNReal.ofReal (seqP k)) (ballSurfMeas m) := by
    intro k
    induction k with
    | zero => simpa [seqP] using hp0_mem
    | succ k ih =>
      have hk_gt : q + 1 < seqP k := by
        linarith [ih.1, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hδ_pos.le]
      have hnext := moser_step_memLp hm hq1 hq2 hlam hf_nn hel hk_gt ih.2
      refine ⟨?_, hnext⟩
      change r₀ + ((k + 1 : ℕ) : ℝ) * δ ≤ (r₀ / 2) * (seqP k - (q - 1))
      push_cast
      have hstep : (r₀ / 2) * (r₀ + (k : ℝ) * δ - (q - 1)) =
          r₀ + δ + (r₀ / 2) * ((k : ℝ) * δ) := by
        dsimp [δ]; ring
      have hge : (k : ℝ) * δ ≤ (r₀ / 2) * ((k : ℝ) * δ) :=
        le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le) (by linarith)
      have hmono := mul_le_mul_of_nonneg_left (sub_le_sub_right ih.1 (q - 1))
        (by linarith : 0 ≤ r₀ / 2)
      linarith
  refine Exists.elim (exists_nat_gt ((r - r₀) / δ)) fun K hK ↦ ?_
  have hr_le : r ≤ seqP K := by
    have h1 := (div_lt_iff₀ hδ_pos).mp hK
    linarith [(hseq_props K).1]
  exact (hseq_props K).2.mono_exponent (ENNReal.ofReal_le_ofReal hr_le)

private lemma stampacchia_decay_zero {ψ : ℝ → ℝ} (hnn : ∀ k, 0 ≤ k → 0 ≤ ψ k)
    (hanti : ∀ {k h}, 0 ≤ k → k ≤ h → ψ h ≤ ψ k) {C₀ β : ℝ} (hC₀ : 0 < C₀) (hβ : 1 < β)
    (hrec : ∀ {k h}, 0 ≤ k → k < h → ψ h ≤ C₀ / (h - k) * (ψ k) ^ β) :
    ∃ K_star : ℝ, 0 < K_star ∧ ψ K_star = 0 := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  set A₀ := ψ 0 + 1
  have hA₀ : 1 ≤ A₀ := by linarith [hnn 0 le_rfl]
  have hA₀_pos : 0 < A₀ := zero_lt_one.trans_le hA₀
  set d := (2 : ℝ) ^ (β / (β - 1)) * C₀ * A₀ ^ (β - 1)
  have hd_pos : 0 < d := by positivity
  let kn : ℕ → ℝ := fun n ↦ d * (1 - (2 : ℝ) ^ (-(n : ℝ)))
  have hkn_nn : ∀ n : ℕ, 0 ≤ kn n := fun n ↦ by
    refine mul_nonneg hd_pos.le (sub_nonneg.mpr ?_)
    simpa using Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
      (neg_nonpos.mpr (Nat.cast_nonneg n))
  have hkn_le_d : ∀ n : ℕ, kn n ≤ d := fun n ↦ by
    dsimp [kn]
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(n : ℝ))]
  have h_ind : ∀ n : ℕ, ψ (kn n) ≤ A₀ * (2 : ℝ) ^ (-(n : ℝ) / (β - 1)) := by
    intro n
    induction n with
    | zero =>
      simp only [kn, Nat.cast_zero, neg_zero, Real.rpow_zero, sub_self, mul_zero, zero_div,
        mul_one]
      dsimp [A₀]; linarith
    | succ n ih =>
      have hdiff : kn (n + 1) - kn n = d * (2 : ℝ) ^ (-((n : ℝ) + 1)) := by
        dsimp [kn]; push_cast
        have h2 : (2 : ℝ) ^ (-(n : ℝ)) = 2 * (2 : ℝ) ^ (-((n : ℝ) + 1)) := by
          rw [show -(n : ℝ) = 1 + (-((n : ℝ) + 1)) by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        rw [h2]; ring
      have hlt : kn n < kn (n + 1) := by
        linarith [hdiff, mul_pos hd_pos
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-((n : ℝ) + 1)))]
      have hstep := hrec (hkn_nn n) hlt
      rw [hdiff] at hstep
      have hpow_le : (ψ (kn n)) ^ β ≤ (A₀ * (2 : ℝ) ^ (-(n : ℝ) / (β - 1))) ^ β :=
        Real.rpow_le_rpow (hnn _ (hkn_nn n)) ih (zero_lt_one.trans hβ).le
      have h1 : C₀ / (d * (2 : ℝ) ^ (-((n : ℝ) + 1))) *
          (A₀ * (2 : ℝ) ^ (-(n : ℝ) / (β - 1))) ^ β =
          A₀ * (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ)) / (β - 1)) := by
        rw [Real.mul_rpow hA₀_pos.le (Real.rpow_nonneg (by norm_num) _),
          ← Real.rpow_mul (by norm_num)]
        have hA_split : A₀ ^ β = A₀ ^ (β - 1) * A₀ := by
          rw [← Real.rpow_add_one hA₀_pos.ne', sub_add_cancel]
        rw [hA_split]
        have h_canc : C₀ / (d * (2 : ℝ) ^ (-((n : ℝ) + 1))) *
            (A₀ ^ (β - 1) * A₀ * (2 : ℝ) ^ (-(n : ℝ) / (β - 1) * β)) =
            A₀ * ((2 : ℝ) ^ (-(β / (β - 1))) * (2 : ℝ) ^ ((n : ℝ) + 1) *
              (2 : ℝ) ^ (-(n : ℝ) / (β - 1) * β)) := by
          dsimp [d]
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (β / (β - 1)),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) ((n : ℝ) + 1)]
          have hb1 : (2 : ℝ) ^ (β / (β - 1)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
          have hb2 : A₀ ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hA₀_pos _).ne'
          have hb3 : (2 : ℝ) ^ ((n : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
          field_simp [hC₀.ne', hb1, hb2, hb3]
        rw [h_canc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2; push_cast; field_simp [hβ1.ne']; ring
      exact hstep.trans ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq h1)
  refine ⟨d, hd_pos, le_antisymm ?_ (hnn d hd_pos.le)⟩
  have hlim : Tendsto (fun n : ℕ ↦ A₀ * ((2 : ℝ) ^ (-(1 / (β - 1)))) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
        (neg_neg_of_pos (one_div_pos.mpr hβ1)))).const_mul A₀
  refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  have heq_pow : ((2 : ℝ) ^ (-(1 / (β - 1)))) ^ n = (2 : ℝ) ^ (-(n : ℝ) / (β - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [heq_pow]
  exact (hanti (hkn_nn n) (hkn_le_d n)).trans (h_ind n)

/-- **Stampacchia boundary $L^\infty$ bound**: the boundary trace `ballTraceL2 m u₁` of any
nonnegative weak Robin solution `u₁` is essentially bounded above on `∂B_1^{m+1}`. -/
theorem exists_ae_le_ballRobin_minimizer_trace {m : ℕ} (hm : 1 ≤ m) {q lam : ℝ}
    (hq1 : 1 < q) (hq2 : 2 ≤ m → q < (m + 1 : ℝ) / (m - 1 : ℝ)) (hlam : 0 < lam)
    {u₁ : W1p volume (unitBallOpen m) 2}
    (hf_nn : ∀ᵐ y ∂ballSurfMeas m, 0 ≤ ballTraceL2 m u₁ y)
    (hel : ∀ φ : W1p volume (unitBallOpen m) 2,
      ballRobinForm m lam u₁ φ =
        ∫ y, (ballTraceL2 m u₁ y) ^ q * (ballTraceL2 m φ y) ∂ballSurfMeas m) :
    ∃ K_star : ℝ, 0 < K_star ∧ ∀ᵐ y ∂ballSurfMeas m, ballTraceL2 m u₁ y ≤ K_star := by
  have _ := isFiniteMeasure_ballSurfMeas m
  have _ : Fact (1 ≤ ENNReal.ofReal (ballMarginExp m q)) := fact_one_le_ballMarginExp hq1 hq2
  let r₀ := ballMarginExp m q
  have hr₀_gt : q + 1 < r₀ := lt_ballMarginExp hq1 hq2
  have hr₀_gt2 : 2 < r₀ := by linarith
  have hr₀_pos : 0 < r₀ := zero_lt_two.trans hr₀_gt2
  let Tr₀ := ballMarginTraceL hm hq1 hq2
  have hTr₀_ae := ballMarginTraceL_ae hm hq1 hq2
  let r := 2 * r₀ / (r₀ - 2)
  have hr_gt2 : 2 < r := by
    dsimp [r]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hqr_ge1 : 1 ≤ q * r := by nlinarith
  have hf_qr : MemLp (ballTraceL2 m u₁) (ENNReal.ofReal (q * r)) (ballSurfMeas m) :=
    memLp_forall_ballRobin_trace hm hq1 hq2 hlam hf_nn hel hqr_ge1
  let g_fn : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ |ballTraceL2 m u₁ y| ^ q
  have hg_memLp : MemLp g_fn (ENNReal.ofReal r) (ballSurfMeas m) := by
    have h1 := hf_qr.abs.norm_rpow_div (ENNReal.ofReal q)
    have hq_pos : 0 < q := zero_lt_one.trans hq1
    rw [ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.ofReal_div_of_pos hq_pos,
      mul_div_cancel_left₀ _ hq_pos.ne'] at h1
    exact h1.ae_eq (ae_of_all _ fun y ↦ by
      dsimp [g_fn]; simp [abs_abs])
  let Mg := (eLpNorm g_fn (ENNReal.ofReal r) (ballSurfMeas m)).toReal + 1
  have hMg_pos : 0 < Mg := by dsimp [Mg]; positivity
  refine Exists.elim (isCoercive_ballRobinForm m hlam) fun c_coer hc_pair ↦ ?_
  have hc_pos := hc_pair.1
  have hc_bound := hc_pair.2
  let f := ⇑(ballTraceL2 m u₁)
  let ψ : ℝ → ℝ := fun k ↦ ((ballSurfMeas m).real {y | k < f y}) ^ (1 / r₀)
  have hψ_nn : ∀ k, 0 ≤ k → 0 ≤ ψ k := fun _ _ ↦ Real.rpow_nonneg measureReal_nonneg _
  have hψ_anti : ∀ {k h}, 0 ≤ k → k ≤ h → ψ h ≤ ψ k := fun {k h} _ hkh ↦
    Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono (fun y (hy : h < f y) ↦ lt_of_le_of_lt hkh hy) (measure_ne_top _ _))
      (by positivity)
  let C₀ := ((‖Tr₀‖ + 1) ^ 2 / c_coer) * Mg
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have hrec : ∀ {k h}, 0 ≤ k → k < h → ψ h ≤ C₀ / (h - k) * (ψ k) ^ (r₀ / 2) :=
    fun {k h} hk hkh ↦ by
      let φk := W1p.posPartAbove ENNReal.ofNat_ne_top hk u₁
      have hlip_k : LipschitzWith 1 (fun t : ℝ ↦ max (t - k) 0) :=
        LipschitzWith.of_dist_le_mul fun a b ↦ by
          simp only [NNReal.coe_one, one_mul, Real.dist_eq]
          rcases le_total (a - k) 0 with ha | ha <;> rcases le_total (b - k) 0 with hb | hb <;>
            simp only [max_eq_right, max_eq_left, ha, hb] <;>
            exact abs_le.mpr ⟨by linarith [le_abs_self (a - b), neg_abs_le (a - b)],
              by linarith [le_abs_self (a - b), neg_abs_le (a - b)]⟩
      have htr_φk : ⇑(ballTraceL2 m φk) =ᵐ[ballSurfMeas m] fun y ↦ max (f y - k) 0 :=
        ballTraceL2_comp_ae hlip_k (by simp [hk])
          (W1p.posPartAbove ENNReal.ofNat_ne_top hk)
          (W1p.continuous_posPartAbove ENNReal.ofNat_ne_top hk)
          (W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hk) u₁
      have hTr₀_φk : ⇑(Tr₀ φk) =ᵐ[ballSurfMeas m] fun y ↦ max (f y - k) 0 :=
        (hTr₀_ae φk).trans htr_φk
      have hgrad_eq : ⟪W1p.gradient u₁, W1p.gradient φk⟫_ℝ = ‖W1p.gradient φk‖ ^ 2 := by
        rw [← one_mul (‖W1p.gradient φk‖ ^ 2)]
        refine l2_inner_eq_const_mul_norm_sq (W1p.gradient u₁) (W1p.gradient φk)
          (W1p.gradient φk) ?_
        filter_upwards [W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top hk u₁] with x hgx
        have h1 : ⟪W1p.gradient u₁ x, W1p.gradient φk x⟫_ℝ =
            ⟪W1p.gradient u₁ x, ({z | k < W1p.value u₁ z}.indicator (W1p.gradient u₁)) x⟫_ℝ :=
          congrArg (⟪W1p.gradient u₁ x, ·⟫_ℝ) hgx
        have h2 : 1 * ⟪W1p.gradient φk x, W1p.gradient φk x⟫_ℝ =
            ⟪({z | k < W1p.value u₁ z}.indicator (W1p.gradient u₁)) x,
              ({z | k < W1p.value u₁ z}.indicator (W1p.gradient u₁)) x⟫_ℝ :=
          (one_mul _).trans (congrArg₂ (⟪·, ·⟫_ℝ) hgx hgx)
        refine h1.trans (Eq.trans ?_ h2.symm)
        by_cases hx : x ∈ {z | k < W1p.value u₁ z}
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, inner_zero_right, inner_zero_left]
      have hbd_le : ‖ballTraceL2 m φk‖ ^ 2 ≤ ⟪ballTraceL2 m u₁, ballTraceL2 m φk⟫_ℝ := by
        rw [← one_mul (‖ballTraceL2 m φk‖ ^ 2)]
        refine l2_const_mul_norm_sq_le_inner (ballTraceL2 m u₁) (ballTraceL2 m φk)
          (ballTraceL2 m φk) ?_
        filter_upwards [htr_φk] with y hy
        exact (congrArg (1 * ·) (congrArg₂ (· * ·) hy hy)).trans_le
          ((max_sub_sq_le_mul_self hk).trans_eq (congrArg (· * f y) hy.symm))
      have hB_le : c_coer * ‖φk‖ ^ 2 ≤ ballRobinForm m lam u₁ φk := calc
        c_coer * ‖φk‖ ^ 2 = c_coer * ‖φk‖ * ‖φk‖ := by ring
        _ ≤ ballRobinForm m lam φk φk := hc_bound φk
        _ = ‖W1p.gradient φk‖ ^ 2 + lam * ‖ballTraceL2 m φk‖ ^ 2 := ballRobinForm_self m lam φk
        _ ≤ ⟪W1p.gradient u₁, W1p.gradient φk⟫_ℝ + lam * ⟪ballTraceL2 m u₁, ballTraceL2 m φk⟫_ℝ :=
            add_le_add (le_of_eq hgrad_eq.symm) (mul_le_mul_of_nonneg_left hbd_le hlam.le)
        _ = ballRobinForm m lam u₁ φk := (ballRobinForm_apply m lam u₁ φk).symm
      let Ak : Set (EuclideanSpace ℝ (Fin (m + 1))) := {y | k < f y}
      have hAk_null : NullMeasurableSet Ak (ballSurfMeas m) :=
        nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable _).aemeasurable
      let ind_Ak : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := Ak.indicator fun _ ↦ 1
      have hrhs_bound : ballRobinForm m lam u₁ φk ≤
          Mg * ‖Tr₀ φk‖ * ((ballSurfMeas m).real Ak) ^ (1 / 2 : ℝ) := by
        rw [hel φk]
        have heq_int : ∫ y, (f y) ^ q * ballTraceL2 m φk y ∂ballSurfMeas m =
            ∫ y, (g_fn y * Tr₀ φk y) * ind_Ak y ∂ballSurfMeas m := by
          refine integral_congr_ae ?_
          filter_upwards [hf_nn, htr_φk, hTr₀_φk] with y hy_nn hy1 hy2
          have hl : (f y) ^ q * ballTraceL2 m φk y = (f y) ^ q * max (f y - k) 0 :=
            congrArg ((f y) ^ q * ·) hy1
          have hr : (g_fn y * Tr₀ φk y) * ind_Ak y =
              (|f y| ^ q * max (f y - k) 0) * (Ak.indicator (fun _ ↦ (1 : ℝ)) y) :=
            congrArg (· * ind_Ak y) (congrArg (g_fn y * ·) hy2)
          refine hl.trans (Eq.trans ?_ hr.symm)
          have habs : |f y| = f y := abs_of_nonneg hy_nn
          rw [habs]
          by_cases hgt : y ∈ Ak
          · rw [Set.indicator_of_mem hgt, mul_one]
          · have hle : f y - k ≤ 0 := sub_nonpos.mpr (not_lt.mp hgt)
            rw [Set.indicator_of_notMem hgt, max_eq_right hle, mul_zero, mul_zero]
        rw [heq_int]
        exact integral_mul_lp_indicator_le hr₀_gt2 hg_memLp (Tr₀ φk) hAk_null
      have hTr_bound : ‖Tr₀ φk‖ ≤ C₀ * ((ballSurfMeas m).real Ak) ^ (1 / 2 : ℝ) :=
        tr_norm_le_of_coercive_bound (norm_nonneg φk) (norm_nonneg Tr₀) hc_pos hMg_pos.le
          (Real.rpow_nonneg measureReal_nonneg _) (Tr₀.le_opNorm φk) (hB_le.trans hrhs_bound)
      have hAh_null : NullMeasurableSet {y | h < f y} (ballSurfMeas m) :=
        nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable _).aemeasurable
      have hcheb_root : (h - k) * ψ h ≤ ‖Tr₀ φk‖ := by
        refine mul_measureReal_rpow_le_norm_lp hr₀_pos (sub_pos.mpr hkh) (Tr₀ φk) hAh_null ?_
        filter_upwards [hTr₀_φk] with y hy
        refine le_of_le_of_eq ?_ (congrArg (fun t : ℝ ↦ |t| ^ r₀) hy.symm)
        by_cases hyh : y ∈ {z | h < f z}
        · have hgt : h < f y := hyh
          rw [Set.indicator_of_mem hyh, max_eq_left (sub_nonneg.mpr (hkh.trans hgt).le),
            abs_of_nonneg (sub_nonneg.mpr (hkh.trans hgt).le)]
          exact Real.rpow_le_rpow (sub_nonneg.mpr hkh.le) (by linarith) hr₀_pos.le
        · rw [Set.indicator_of_notMem hyh]
          exact Real.rpow_nonneg (abs_nonneg _) _
      have hψk_pow : ((ballSurfMeas m).real Ak) ^ (1 / 2 : ℝ) = (ψ k) ^ (r₀ / 2) := by
        dsimp [ψ, Ak]
        rw [← Real.rpow_mul measureReal_nonneg]
        congr 1; field_simp [hr₀_pos.ne']
      rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr hkh), ← hψk_pow]
      exact hcheb_root.trans hTr_bound
  refine Exists.elim (stampacchia_decay_zero hψ_nn hψ_anti hC₀_pos
    (by linarith : 1 < r₀ / 2) hrec) fun K_star hK_pair ↦ ?_
  have hK_pos := hK_pair.1
  have hψ_zero := hK_pair.2
  refine ⟨K_star, hK_pos, ?_⟩
  have hreal_zero : (ballSurfMeas m).real {y | K_star < f y} = 0 := by
    have h1 := congrArg (fun x : ℝ ↦ x ^ r₀) hψ_zero
    dsimp [ψ] at h1
    rw [Real.zero_rpow hr₀_pos.ne', ← Real.rpow_mul measureReal_nonneg,
      one_div_mul_cancel hr₀_pos.ne', Real.rpow_one] at h1
    exact h1
  have hmeas_zero : ballSurfMeas m {y | K_star < f y} = 0 := by
    rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)]
      at hreal_zero
  rw [ae_iff]
  convert hmeas_zero using 2
  ext y; simp only [Set.mem_ofPred_eq, not_le]; exact Iff.rfl

end PaperLib.Sobolev

end
