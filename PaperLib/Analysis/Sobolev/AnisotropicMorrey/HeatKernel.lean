/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# 1D Heat-Kernel Morrey Estimate for $C^2$ Functions on $\mathbb{R}^2$

Integrating the 1D heat kernel $K(x, y)$ against $(\partial_y + \partial_{xx})(v(x_0 + x,
y_0 + y)\zeta(x, y))$ on $(0, 1) \times (-1, 1)$ and integrating $-2 K (\partial_x \zeta) v_x$
once by parts in $x$ eliminates $v_x$, yielding a local $L^q(B_2(z_0))$ pointwise bound for
$q > 3/2$ ($q' < 3$).

## Main declarations

* `TauCeti.exists_abs_le_of_contDiff_two_aniso`: 1D heat-kernel Morrey estimate for $C^2$
  functions on $\mathbb{R}^2$ when $3/2 < q$.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
local notation "e₁" => (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))

section HeatKernelMorrey

private lemma contDiff_dir {f : E₂ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 1) f)
    (v : E₂) : ContDiff ℝ n (fun w ↦ fderiv ℝ f w v) :=
  (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

private def toE₂Equiv : ℝ × ℝ ≃ᵐ E₂ :=
  (@MeasurableEquiv.finTwoArrow ℝ _).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma toE₂Equiv_apply (p : ℝ × ℝ) : toE₂Equiv p = p.1 • e₀ + p.2 • e₁ := by
  ext i; fin_cases i <;> simp [toE₂Equiv]

private lemma continuous_toE₂Equiv : Continuous (toE₂Equiv : ℝ × ℝ → E₂) := by
  simp_rw [funext toE₂Equiv_apply]; fun_prop

private lemma measurePreserving_toE₂Equiv : MeasurePreserving toE₂Equiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma norm_toE₂Equiv_lt_two {p : ℝ × ℝ} (hp1 : |p.1| < 1) (hp2 : |p.2| < 1) :
    ‖toE₂Equiv p‖ < 2 := by
  rw [toE₂Equiv_apply, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]
  have hsq : ‖p.1 • e₀ + p.2 • e₁‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [hsq]; linarith [(sq_lt_one_iff_abs_lt_one p.1).2 hp1, (sq_lt_one_iff_abs_lt_one p.2).2 hp2]

private def cutoff1D : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

private lemma continuous_cutoff1D_d1 : Continuous (deriv cutoff1D) :=
  ((cutoff1D.contDiff (n := (⊤ : ℕ∞))).iterate_deriv 1).continuous

private lemma continuous_cutoff1D_d2 : Continuous (deriv (deriv cutoff1D)) := by
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using
    ((cutoff1D.contDiff (n := (⊤ : ℕ∞))).iterate_deriv 2).continuous

private lemma cutoff1D_eq_zero_of_le {t : ℝ} (ht : 3 / 4 ≤ |t|) : cutoff1D t = 0 := by
  rw [← Function.notMem_support, cutoff1D.support_eq, mem_ball_zero_iff]
  simpa [cutoff1D, Real.norm_eq_abs] using ht

private lemma deriv_cutoff1D_eq_zero_of_lt {t : ℝ} (ht : |t| < 1 / 2) : deriv cutoff1D t = 0 := by
  rw [(cutoff1D.eventuallyEq_one_of_mem_ball
    (by simpa [cutoff1D, Real.norm_eq_abs] using ht)).deriv_eq]; simp

private lemma deriv_deriv_cutoff1D_eq_zero_of_lt {t : ℝ} (ht : |t| < 1 / 2) :
    deriv (deriv cutoff1D) t = 0 := by
  have hev : deriv cutoff1D =ᶠ[𝓝 t] 0 := eventually_of_mem (isOpen_ball.mem_nhds
    (by rwa [mem_ball_zero_iff, Real.norm_eq_abs])) fun s hs ↦
      deriv_cutoff1D_eq_zero_of_lt (by rwa [mem_ball_zero_iff, Real.norm_eq_abs] at hs)
  rw [hev.deriv_eq]; simp

private lemma deriv_cutoff1D_eq_zero_of_gt {t : ℝ} (ht : 3 / 4 < |t|) : deriv cutoff1D t = 0 := by
  have hev : (cutoff1D : ℝ → ℝ) =ᶠ[𝓝 t] 0 := eventually_of_mem
    (isClosed_closedBall.isOpen_compl.mem_nhds
      (by rwa [mem_compl_iff, mem_closedBall_zero_iff, Real.norm_eq_abs, not_le])) fun s hs ↦
      cutoff1D_eq_zero_of_le (le_of_lt (by
        rwa [mem_compl_iff, mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at hs))
  rw [hev.deriv_eq]; simp

private lemma cutoff1D_bounds : ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
    (∀ t, |deriv cutoff1D t| ≤ M₁) ∧ (∀ t, |deriv (deriv cutoff1D) t| ≤ M₂) := by
  obtain ⟨M₁, hM₁⟩ := continuous_cutoff1D_d1.bounded_above_of_compact_support
    cutoff1D.hasCompactSupport.deriv
  obtain ⟨M₂, hM₂⟩ := continuous_cutoff1D_d2.bounded_above_of_compact_support
    cutoff1D.hasCompactSupport.deriv.deriv
  exact ⟨max M₁ 0, max M₂ 0, le_max_right _ _, le_max_right _ _,
    fun t ↦ (hM₁ t).trans (le_max_left _ _), fun t ↦ (hM₂ t).trans (le_max_left _ _)⟩

private def heatKernel1D (x y : ℝ) : ℝ :=
  if 0 < y then (4 * Real.pi * y) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * y)) else 0

private lemma heatKernel1D_nonneg (x y : ℝ) : 0 ≤ heatKernel1D x y := by
  unfold heatKernel1D; split_ifs <;> positivity

private lemma heatKernel1D_eq_of_pos (x : ℝ) {y : ℝ} (hy : 0 < y) :
    heatKernel1D x y = (4 * Real.pi * y) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * y)) :=
  ite_eq_left_iff.2 fun h ↦ absurd hy h

private lemma continuousOn_heatKernel1D {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × ℝ ↦ heatKernel1D p.1 p.2) (Set.univ ×ˢ Set.Ici ε) := by
  refine ContinuousOn.congr ?_ fun p hp ↦ heatKernel1D_eq_of_pos p.1 (hε.trans_le hp.2)
  refine ContinuousOn.mul (ContinuousOn.rpow_const (by fun_prop) fun p hp ↦ Or.inl ?_)
    (ContinuousOn.rexp (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_)) <;>
    exact (by have : 0 < p.2 := hε.trans_le hp.2; positivity)

private lemma continuous_heatKernel1D_x {y : ℝ} (hy : 0 < y) :
    Continuous (fun x ↦ heatKernel1D x y) :=
  (continuousOn_heatKernel1D hy).comp_continuous (continuous_id.prodMk continuous_const)
    fun _ ↦ ⟨trivial, le_rfl⟩

private lemma hasDerivAt_heatKernel1D_x (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ heatKernel1D t y) ((-x / (2 * y)) * heatKernel1D x y) x := by
  rw [show (fun t ↦ heatKernel1D t y) =
    fun t ↦ (4 * Real.pi * y) ^ (-(1 / 2 : ℝ)) * Real.exp (-t ^ 2 / (4 * y)) from
      funext fun t ↦ heatKernel1D_eq_of_pos t hy, heatKernel1D_eq_of_pos x hy]
  have hd0 : HasDerivAt (fun t ↦ -t ^ 2 / (4 * y)) (-(2 * x ^ (2 - 1)) / (4 * y)) x :=
    (hasDerivAt_pow 2 x).neg.div_const (4 * y)
  have hd : HasDerivAt (fun t ↦ -t ^ 2 / (4 * y)) (-x / (2 * y)) x :=
    hd0.congr_deriv (by ring)
  convert (hd.exp.const_mul ((4 * Real.pi * y) ^ (-(1 / 2 : ℝ)))).congr_deriv ?_ using 1; ring

private lemma hasDerivAt_heatKernel1D_dx (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ (-t / (2 * y)) * heatKernel1D t y)
      ((x ^ 2 / (4 * y ^ 2) - 1 / (2 * y)) * heatKernel1D x y) x := by
  have h1 : HasDerivAt (fun t ↦ -t / (2 * y)) (-1 / (2 * y)) x := by
    simpa using (hasDerivAt_id x).neg.div_const (2 * y)
  convert (h1.mul (hasDerivAt_heatKernel1D_x x hy)).congr_deriv ?_ using 1; field_simp; ring

private lemma hasDerivAt_heatKernel1D_y (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun s ↦ heatKernel1D x s)
      ((x ^ 2 / (4 * y ^ 2) - 1 / (2 * y)) * heatKernel1D x y) y := by
  refine HasDerivAt.congr_of_eventuallyEq ?_ (eventually_of_mem (Ioi_mem_nhds hy) fun s hs ↦
    heatKernel1D_eq_of_pos x hs)
  rw [heatKernel1D_eq_of_pos x hy]
  have hpow0 : HasDerivAt (fun s ↦ 4 * Real.pi * s) (4 * Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul (4 * Real.pi)
  have hpow : HasDerivAt (fun s ↦ (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)))
      ((-1 / (2 * y)) * (4 * Real.pi * y) ^ (-(1 / 2 : ℝ))) y := by
    refine (hpow0.rpow_const (Or.inl (by positivity))).congr_deriv ?_
    rw [Real.rpow_sub (by positivity), Real.rpow_one, div_eq_mul_inv]; field_simp
  have hexp : HasDerivAt (fun s ↦ Real.exp (-x ^ 2 / (4 * s)))
      ((x ^ 2 / (4 * y ^ 2)) * Real.exp (-x ^ 2 / (4 * y))) y := by
    have hinv : HasDerivAt (fun s ↦ (-x ^ 2 / 4) * s⁻¹) (x ^ 2 / (4 * y ^ 2)) y := by
      convert ((hasDerivAt_inv hy.ne').const_mul (-x ^ 2 / 4)).congr_deriv ?_ using 1; field_simp
    rw [show (fun s ↦ (-x ^ 2 / 4) * s⁻¹) = fun s ↦ -x ^ 2 / (4 * s) by ext s; ring] at hinv
    convert hinv.exp using 1; ring
  convert (hpow.mul hexp).congr_deriv ?_ using 1; ring

private lemma heatKernel1D_gaussian_eq {y : ℝ} (hy : 0 < y) :
    (fun x ↦ heatKernel1D x y) =
      fun x ↦ (4 * Real.pi * y) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / (4 * y)) * x ^ 2) := by
  ext x; rw [heatKernel1D_eq_of_pos x hy]; ring_nf

private lemma integral_heatKernel1D {y : ℝ} (hy : 0 < y) : ∫ x : ℝ, heatKernel1D x y = 1 := by
  rw [heatKernel1D_gaussian_eq hy, integral_const_mul, integral_gaussian (1 / (4 * y)),
    show Real.pi / (1 / (4 * y)) = 4 * Real.pi * y by field_simp, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (by positivity))

private lemma integrable_heatKernel1D {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ ↦ heatKernel1D x y) := by
  rw [heatKernel1D_gaussian_eq hy]; exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

private lemma one_le_abs_of_notMem_Icc {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) : 1 ≤ |x| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · exact le_trans (by linarith) (neg_le_abs x)
  · exact le_trans h.le (le_abs_self x)

private lemma tendsto_integral_heatKernel1D_mul {w : ℝ → ℝ → ℝ}
    (hw : Continuous (Function.uncurry w)) (hw_supp : ∀ x y, 1 ≤ |x| → w x y = 0) :
    Tendsto (fun ε ↦ ∫ x in (-1 : ℝ)..1, heatKernel1D x ε * w x ε) (𝓝[>] 0) (𝓝 (w 0 0)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hw.abs.continuousOn
  let M' := max M 0
  have hM0 : 0 ≤ M' := le_max_right _ _
  have hM' : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |w x y| ≤ M' :=
    fun x hx y hy ↦ (hM ⟨(x, y), ⟨hx, hy⟩, rfl⟩).trans (le_max_left _ _)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ, hδw⟩ := Metric.continuousAt_iff.1 hw.continuousAt (η / 2) (by positivity)
  let d := min δ 1
  have hδ' : 0 < d := lt_min hδ zero_lt_one
  have hexp_lim : Tendsto (fun ε : ℝ ↦ 2 * Real.sqrt 2 * M' *
      Real.exp (-d ^ 2 / (8 * ε))) (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun ε : ℝ ↦ -d ^ 2 / (8 * ε)) (𝓝[>] 0) atBot := by
      rw [show (fun ε : ℝ ↦ -d ^ 2 / (8 * ε)) = fun ε ↦ -(d ^ 2 / 8 * ε⁻¹) by ext ε; ring]
      exact tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity))
    simpa using (Real.tendsto_exp_atBot.comp hdiv).const_mul (2 * Real.sqrt 2 * M')
  obtain ⟨r₁, hr₁, hr₁_bound⟩ := Metric.tendsto_nhdsWithin_nhds.1 hexp_lim (η / 2) (by positivity)
  refine ⟨min r₁ d, lt_min hr₁ hδ', fun ε hε0 hεdist ↦ ?_⟩
  have hεpos : 0 < ε := hε0
  rw [Real.dist_eq, sub_zero, abs_of_pos hεpos] at hεdist
  have hε_lt_d : ε < d := hεdist.trans_le (min_le_right _ _)
  have hint_eq :
      ∫ x in (-1 : ℝ)..1, heatKernel1D x ε * w x ε = ∫ x : ℝ, heatKernel1D x ε * w x ε := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [hw_supp x ε (one_le_abs_of_notMem_Icc hx)]
  have hbdd_w (x : ℝ) : |w x ε| ≤ M' := by
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · exact hM' x hx ε ⟨hεpos.le, (hε_lt_d.trans_le (min_le_right _ _)).le⟩
    · simp [hw_supp x ε (one_le_abs_of_notMem_Icc hx), hM0]
  have hK := integrable_heatKernel1D hεpos
  have hKw : Integrable (fun x ↦ heatKernel1D x ε * w x ε) :=
    (hK.mul_const M').mono' ((continuous_heatKernel1D_x hεpos).aestronglyMeasurable.mul
      (hw.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel1D_nonneg x ε)]
        exact mul_le_mul_of_nonneg_left (hbdd_w x) (heatKernel1D_nonneg x ε))
  rw [hint_eq, Real.dist_eq, show (∫ x : ℝ, heatKernel1D x ε * w x ε) - w 0 0 =
      ∫ x : ℝ, heatKernel1D x ε * (w x ε - w 0 0) by
    simp_rw [mul_sub]
    rw [integral_sub hKw (hK.mul_const _), integral_mul_const,
      integral_heatKernel1D hεpos, one_mul]]
  let f₁ : ℝ → ℝ := fun x ↦ (η / 2) * heatKernel1D x ε
  let f₂ : ℝ → ℝ := fun x ↦ (2 * M' * Real.exp (-d ^ 2 / (8 * ε))) *
    ((4 * Real.pi * ε) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / (8 * ε)) * x ^ 2))
  have hf₁ : Integrable f₁ := hK.const_mul _
  have hf₂ : Integrable f₂ := ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).const_mul _
  have hpt (x : ℝ) : ‖heatKernel1D x ε * (w x ε - w 0 0)‖ ≤ f₁ x + f₂ x := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel1D_nonneg x ε)]
    by_cases hx : |x| < d
    · have hdist : dist (x, ε) (0, 0) < δ := by
        rw [Prod.dist_eq, max_lt_iff]; simp only [Real.dist_eq, sub_zero, abs_of_pos hεpos]
        exact ⟨hx.trans_le (min_le_left _ _), hε_lt_d.trans_le (min_le_left _ _)⟩
      have hwdiff : |w x ε - w 0 0| ≤ η / 2 := (Real.dist_eq (w x ε) (w 0 0) ▸ hδw hdist).le
      exact (mul_le_mul_of_nonneg_left hwdiff (heatKernel1D_nonneg x ε)).trans_eq
        (by dsimp only [f₁]; ring) |>.trans (le_add_of_nonneg_right (by positivity))
    · have hw0 : |w 0 0| ≤ M' := hM' 0 ⟨by norm_num, by norm_num⟩ 0 ⟨le_rfl, zero_le_one⟩
      have hd2 : d ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs d, ← sq_abs x, abs_of_pos hδ']; exact pow_le_pow_left₀ hδ'.le (not_lt.1 hx) 2
      have hexp : Real.exp (-x ^ 2 / (4 * ε)) ≤
          Real.exp (-d ^ 2 / (8 * ε)) * Real.exp (-(1 / (8 * ε)) * x ^ 2) := by
        rw [← Real.exp_add]; gcongr
        have : d ^ 2 / (8 * ε) ≤ x ^ 2 / (8 * ε) := div_le_div_of_nonneg_right hd2 (by positivity)
        rw [show -x ^ 2 / (4 * ε) = -(x ^ 2 / (8 * ε)) + -(1 / (8 * ε)) * x ^ 2 by ring,
          show -d ^ 2 / (8 * ε) = -(d ^ 2 / (8 * ε)) by ring]; gcongr
      calc heatKernel1D x ε * |w x ε - w 0 0|
          ≤ heatKernel1D x ε * (2 * M') := mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (by linarith [hbdd_w x])) (heatKernel1D_nonneg x ε)
        _ ≤ f₂ x := by
            rw [heatKernel1D_eq_of_pos x hεpos]
            calc ((4 * Real.pi * ε) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * ε))) * (2 * M')
                ≤ ((4 * Real.pi * ε) ^ (-(1 / 2 : ℝ)) * (Real.exp (-d ^ 2 / (8 * ε)) *
                    Real.exp (-(1 / (8 * ε)) * x ^ 2))) * (2 * M') := by gcongr
              _ = f₂ x := by simp only [f₂]; ring
        _ ≤ f₁ x + f₂ x :=
            le_add_of_nonneg_left (mul_nonneg (by positivity) (heatKernel1D_nonneg x ε))
  have hnorm := norm_integral_le_of_norm_le (hf₁.add hf₂) (ae_of_all _ hpt)
  change |∫ x : ℝ, heatKernel1D x ε * (w x ε - w 0 0)| ≤ ∫ x, f₁ x + f₂ x at hnorm
  rw [integral_add hf₁ hf₂, show ∫ x, f₁ x = η / 2 by
    simp only [f₁, integral_const_mul, integral_heatKernel1D hεpos, mul_one],
    show ∫ x, f₂ x = 2 * Real.sqrt 2 * M' * Real.exp (-d ^ 2 / (8 * ε)) by
      simp only [f₂, integral_const_mul, integral_gaussian (1 / (8 * ε))]
      rw [show Real.pi / (1 / (8 * ε)) = 2 * (4 * Real.pi * ε) by field_simp; ring,
        Real.sqrt_mul zero_le_two, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      have hsqne : Real.sqrt (4 * Real.pi * ε) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
      field_simp [hsqne]] at hnorm
  have htail := hr₁_bound hε0
    (by simpa [Real.dist_eq, abs_of_pos hεpos] using hεdist.trans_le (min_le_left r₁ d))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at htail
  linarith

private lemma continuousOn_to_integrable_prod {a b c d : ℝ} {F : ℝ × ℝ → ℝ}
    (hf : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    Integrable F ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  rw [Measure.prod_restrict]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma intervalIntegral_swap_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hf : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ∫ y in c..d, (∫ x in a..b, F (x, y)) = ∫ x in a..b, (∫ y in c..d, F (x, y)) := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact (integral_integral_swap (f := fun x y ↦ F (x, y)) (continuousOn_to_integrable_prod hf)).symm

private lemma intervalIntegrable_integral_right {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hf : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun y ↦ ∫ x in a..b, F (x, y)) volume c d := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).2
    (continuousOn_to_integrable_prod hf).integral_prod_right

private lemma intervalIntegrable_integral_left {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hf : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun x ↦ ∫ y in c..d, F (x, y)) volume a b := by
  simp_rw [intervalIntegral.integral_of_le hcd]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    (continuousOn_to_integrable_prod hf).integral_prod_left

private def boundaryKernel (x y : ℝ) : ℝ :=
  heatKernel1D x y * cutoff1D x * deriv cutoff1D y -
    2 * ((-x / (2 * y)) * heatKernel1D x y) * deriv cutoff1D x * cutoff1D y -
    heatKernel1D x y * deriv (deriv cutoff1D) x * cutoff1D y

private lemma continuousOn_boundaryKernel {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × ℝ ↦ boundaryKernel p.1 p.2) (Icc (-1 : ℝ) 1 ×ˢ Icc ε 1) := by
  have hK := (continuousOn_heatKernel1D hε).mono fun p (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc ε 1) ↦
    ⟨trivial, hp.2.1⟩
  have hχ0 := cutoff1D.continuous
  have hχ1 := continuous_cutoff1D_d1
  have hχ2 := continuous_cutoff1D_d2
  have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ -p.1 / (2 * p.2)) (Icc (-1 : ℝ) 1 ×ˢ Icc ε 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦
      mul_ne_zero two_ne_zero (hε.trans_le hp.2.1).ne'
  unfold boundaryKernel
  exact ((hK.mul (by fun_prop)).mul (by fun_prop)).sub
    ((((hdiv.mul hK).const_mul 2).mul (by fun_prop)).mul (by fun_prop)) |>.sub
    ((hK.mul (by fun_prop)).mul (by fun_prop))

private lemma measurable_boundaryKernel :
    Measurable (fun p : ℝ × ℝ ↦ boundaryKernel p.1 p.2) := by
  have hK : Measurable (fun p : ℝ × ℝ ↦ heatKernel1D p.1 p.2) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop) measurable_const
  have hχ0 := cutoff1D.continuous.measurable
  have hχ1 := continuous_cutoff1D_d1.measurable
  have hχ2 := continuous_cutoff1D_d2.measurable
  unfold boundaryKernel; fun_prop

private lemma aniso_ibp_heatKernel_identity {v : E₂ → ℝ} (hv : ContDiff ℝ 2 v)
    (z₀ : E₂) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let v₀ : ℝ → ℝ → ℝ := fun x y ↦ v (z₀ + toE₂Equiv (x, y))
    let vxx : ℝ → ℝ → ℝ := fun x y ↦
      fderiv ℝ (fun w ↦ fderiv ℝ v w e₀) (z₀ + toE₂Equiv (x, y)) e₀
    let vy : ℝ → ℝ → ℝ := fun x y ↦ fderiv ℝ v (z₀ + toE₂Equiv (x, y)) e₁
    ∫ x in (-1 : ℝ)..1, heatKernel1D x ε * (v₀ x ε * cutoff1D x * cutoff1D ε) =
      - ∫ y in ε..1, ∫ x in (-1 : ℝ)..1,
          (heatKernel1D x y * (cutoff1D x * cutoff1D y) * (vy x y + vxx x y) +
            boundaryKernel x y * v₀ x y) := by
  intro v₀ vxx vy
  let vx : ℝ → ℝ → ℝ := fun x y ↦ fderiv ℝ v (z₀ + toE₂Equiv (x, y)) e₀
  let w : ℝ → ℝ → ℝ := fun x y ↦ v₀ x y * cutoff1D x * cutoff1D y
  let wx : ℝ → ℝ → ℝ := fun x y ↦
    vx x y * cutoff1D x * cutoff1D y + v₀ x y * deriv cutoff1D x * cutoff1D y
  let wxx : ℝ → ℝ → ℝ := fun x y ↦
    vxx x y * cutoff1D x * cutoff1D y + 2 * vx x y * deriv cutoff1D x * cutoff1D y +
      v₀ x y * deriv (deriv cutoff1D) x * cutoff1D y
  let wy : ℝ → ℝ → ℝ := fun x y ↦
    vy x y * cutoff1D x * cutoff1D y + v₀ x y * cutoff1D x * deriv cutoff1D y
  have hv0_c : Continuous (fun p : ℝ × ℝ ↦ v₀ p.1 p.2) :=
    hv.continuous.comp (continuous_const.add continuous_toE₂Equiv)
  have hvx_c : Continuous (fun p : ℝ × ℝ ↦ vx p.1 p.2) :=
    (contDiff_dir (n := 1) hv e₀).continuous.comp (continuous_const.add continuous_toE₂Equiv)
  have hvxx_c : Continuous (fun p : ℝ × ℝ ↦ vxx p.1 p.2) :=
    (contDiff_dir (n := 0) (contDiff_dir (n := 1) hv e₀) e₀).continuous.comp
      (continuous_const.add continuous_toE₂Equiv)
  have hvy_c : Continuous (fun p : ℝ × ℝ ↦ vy p.1 p.2) :=
    (contDiff_dir (n := 1) hv e₁).continuous.comp (continuous_const.add continuous_toE₂Equiv)
  have hχ0 := cutoff1D.continuous
  have hχ1 := continuous_cutoff1D_d1
  have hχ2 := continuous_cutoff1D_d2
  have hshift_x (x y : ℝ) : HasDerivAt (fun t : ℝ ↦ z₀ + toE₂Equiv (t, y)) e₀ x := by
    rw [show (fun t : ℝ ↦ z₀ + toE₂Equiv (t, y)) = fun t ↦ (z₀ + y • e₁) + t • e₀ by
      ext t i; simp [toE₂Equiv_apply]; ring]
    simpa using (((hasDerivAt_id x).smul_const e₀).const_add (z₀ + y • e₁))
  have hshift_y (x y : ℝ) : HasDerivAt (fun s : ℝ ↦ z₀ + toE₂Equiv (x, s)) e₁ y := by
    rw [show (fun s : ℝ ↦ z₀ + toE₂Equiv (x, s)) = fun s ↦ (z₀ + x • e₀) + s • e₁ by
      ext s i; simp [toE₂Equiv_apply]; ring]
    simpa using (((hasDerivAt_id y).smul_const e₁).const_add (z₀ + x • e₀))
  have hv_dx (x y : ℝ) : HasDerivAt (fun t ↦ v₀ t y) (vx x y) x := by
    simpa [v₀, vx, Function.comp_def] using
      (hv.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt x (hshift_x x y)
  have hv_dy (x y : ℝ) : HasDerivAt (fun s ↦ v₀ x s) (vy x y) y := by
    simpa [v₀, vy, Function.comp_def] using
      (hv.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt y (hshift_y x y)
  have hvx_dx (x y : ℝ) : HasDerivAt (fun t ↦ vx t y) (vxx x y) x := by
    simpa [vx, vxx, Function.comp_def] using
      ((contDiff_dir (n := 1) hv e₀).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
        x (hshift_x x y)
  have hχ_d1 (t : ℝ) : HasDerivAt (cutoff1D : ℝ → ℝ) (deriv cutoff1D t) t :=
    ((cutoff1D.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) t).hasDerivAt
  have hχ_d2 (t : ℝ) : HasDerivAt (deriv cutoff1D) (deriv (deriv cutoff1D) t) t :=
    (((cutoff1D.contDiff (n := (⊤ : ℕ∞))).iterate_deriv 1).differentiable (by simp) t).hasDerivAt
  have hw_dx (x y : ℝ) : HasDerivAt (fun t ↦ w t y) (wx x y) x := by
    convert ((hv_dx x y).mul (hχ_d1 x)).mul_const (cutoff1D y) using 1; simp [wx]; ring
  have hwx_dx (x y : ℝ) : HasDerivAt (fun t ↦ wx t y) (wxx x y) x := by
    convert (((hvx_dx x y).mul (hχ_d1 x)).mul_const (cutoff1D y)).add
      (((hv_dx x y).mul (hχ_d2 x)).mul_const (cutoff1D y)) using 1; simp [wxx]; ring
  have hw_dy (x y : ℝ) : HasDerivAt (fun s ↦ w x s) (wy x y) y := by
    convert ((hv_dy x y).mul_const (cutoff1D x)).mul (hχ_d1 y) using 1
  have hK_on : ContinuousOn (fun p : ℝ × ℝ ↦ heatKernel1D p.1 p.2)
      (Icc (-1 : ℝ) 1 ×ˢ Icc ε 1) :=
    (continuousOn_heatKernel1D hε0).mono fun p hp ↦ ⟨trivial, hp.2.1⟩
  have hKK_on : ContinuousOn (fun p : ℝ × ℝ ↦
      (p.1 ^ 2 / (4 * p.2 ^ 2) - 1 / (2 * p.2)) * heatKernel1D p.1 p.2)
      (Icc (-1 : ℝ) 1 ×ˢ Icc ε 1) :=
    ((ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ by
        have : 0 < p.2 := hε0.trans_le hp.2.1; positivity).sub
      (ContinuousOn.div continuousOn_const (by fun_prop) fun p hp ↦ by
        have : 0 < p.2 := hε0.trans_le hp.2.1; positivity)).mul hK_on
  have hwy_on : ContinuousOn (fun p : ℝ × ℝ ↦ heatKernel1D p.1 p.2 * wy p.1 p.2)
      (Icc (-1 : ℝ) 1 ×ˢ Icc ε 1) := hK_on.mul (by fun_prop)
  have hwxx_on : ContinuousOn (fun p : ℝ × ℝ ↦ heatKernel1D p.1 p.2 * wxx p.1 p.2)
      (Icc (-1 : ℝ) 1 ×ˢ Icc ε 1) := hK_on.mul (by fun_prop)
  have hKw_on : ContinuousOn (fun p : ℝ × ℝ ↦
      ((p.1 ^ 2 / (4 * p.2 ^ 2) - 1 / (2 * p.2)) * heatKernel1D p.1 p.2) * w p.1 p.2)
      (Icc (-1 : ℝ) 1 ×ˢ Icc ε 1) := hKK_on.mul (by fun_prop)
  have hKe_on : Continuous (fun x ↦ heatKernel1D x ε * w x ε) :=
    (continuous_heatKernel1D_x hε0).mul (by fun_prop)
  have hibp_y {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : ∫ y in ε..1, heatKernel1D x y * wy x y =
      - (heatKernel1D x ε * w x ε) -
        ∫ y in ε..1, ((x ^ 2 / (4 * y ^ 2) - 1 / (2 * y)) * heatKernel1D x y) * w x y := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y hy ↦ hasDerivAt_heatKernel1D_y x (hε0.trans_le (Set.uIcc_of_le hε1 ▸ hy).1))
      (fun y _ ↦ hw_dy x y)
      ((hKK_on.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨hx, hy⟩).intervalIntegrable_of_Icc hε1)
      ((by fun_prop : Continuous (fun y ↦ wy x y)).intervalIntegrable ε 1)
    have hw1 : w x 1 = 0 := by simp [w, cutoff1D_eq_zero_of_le (show (3 / 4 : ℝ) ≤ |1| by norm_num)]
    rw [hw1, mul_zero, zero_sub] at hibp; exact hibp
  have hibp_xx {y : ℝ} (hy : 0 < y) : ∫ x in (-1 : ℝ)..1, heatKernel1D x y * wxx x y =
      ∫ x in (-1 : ℝ)..1, ((x ^ 2 / (4 * y ^ 2) - 1 / (2 * y)) * heatKernel1D x y) * w x y := by
    have hKy := continuous_heatKernel1D_x hy
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hasDerivAt_heatKernel1D_x x hy) (fun x _ ↦ hwx_dx x y)
      ((by fun_prop : Continuous (fun x ↦ (-x / (2 * y)) * heatKernel1D x y)).intervalIntegrable
        (-1) 1) ((by fun_prop : Continuous (fun x ↦ wxx x y)).intervalIntegrable (-1) 1)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hasDerivAt_heatKernel1D_dx x hy) (fun x _ ↦ hw_dx x y)
      ((by fun_prop : Continuous (fun x ↦
        (x ^ 2 / (4 * y ^ 2) - 1 / (2 * y)) * heatKernel1D x y)).intervalIntegrable (-1) 1)
      ((by fun_prop : Continuous (fun x ↦ wx x y)).intervalIntegrable (-1) 1)
    simp only [w, wx, cutoff1D_eq_zero_of_le (show (3 / 4 : ℝ) ≤ |1| by norm_num),
      cutoff1D_eq_zero_of_le (show (3 / 4 : ℝ) ≤ |-1| by norm_num),
      deriv_cutoff1D_eq_zero_of_gt (show (3 / 4 : ℝ) < |1| by norm_num),
      deriv_cutoff1D_eq_zero_of_gt (show (3 / 4 : ℝ) < |-1| by norm_num),
      mul_zero, zero_mul, add_zero, sub_zero] at hibp1 hibp2
    linarith
  have hibp_vx {y : ℝ} (hy : 0 < y) :
      ∫ x in (-1 : ℝ)..1, (2 * heatKernel1D x y * deriv cutoff1D x * cutoff1D y) * vx x y =
        - ∫ x in (-1 : ℝ)..1, 2 * (((-x / (2 * y)) * heatKernel1D x y) * deriv cutoff1D x +
          heatKernel1D x y * deriv (deriv cutoff1D) x) * cutoff1D y * v₀ x y := by
    have hKy := continuous_heatKernel1D_x hy
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x ↦ 2 * heatKernel1D x y * deriv cutoff1D x * cutoff1D y) (v := fun x ↦ v₀ x y)
      (fun x _ ↦ by
        convert (((hasDerivAt_heatKernel1D_x x hy).const_mul 2).mul (hχ_d2 x)).mul_const
          (cutoff1D y) using 1; ring)
      (fun x _ ↦ hv_dx x y)
      ((by fun_prop : Continuous (fun x ↦ 2 * (((-x / (2 * y)) * heatKernel1D x y) *
        deriv cutoff1D x + heatKernel1D x y * deriv (deriv cutoff1D) x) *
        cutoff1D y)).intervalIntegrable (-1) 1)
      ((by fun_prop : Continuous (fun x ↦ vx x y)).intervalIntegrable (-1) 1)
    have hd1 : deriv cutoff1D 1 = 0 := deriv_cutoff1D_eq_zero_of_gt (by norm_num)
    have hd_neg1 : deriv cutoff1D (-1) = 0 := deriv_cutoff1D_eq_zero_of_gt (by norm_num)
    rw [hd1, hd_neg1] at hibp; simp only [mul_zero, zero_mul, sub_zero] at hibp; linarith
  have hLHS : ∫ y in ε..1, ∫ x in (-1 : ℝ)..1,
      (heatKernel1D x y * wy x y + heatKernel1D x y * wxx x y) =
      - ∫ x in (-1 : ℝ)..1, heatKernel1D x ε * w x ε := by
    have h_inner (y : ℝ) (hy : y ∈ Icc ε 1) :
        ∫ x in (-1 : ℝ)..1, (heatKernel1D x y * wy x y + heatKernel1D x y * wxx x y) =
          (∫ x in (-1 : ℝ)..1, heatKernel1D x y * wy x y) +
            (∫ x in (-1 : ℝ)..1, heatKernel1D x y * wxx x y) :=
      intervalIntegral.integral_add
        ((hwy_on.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦
          ⟨Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hx, hy⟩).intervalIntegrable_of_Icc
          (by norm_num))
        ((hwxx_on.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦
          ⟨Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hx, hy⟩).intervalIntegrable_of_Icc
          (by norm_num))
    rw [intervalIntegral.integral_congr (fun y hy ↦ h_inner y (Set.uIcc_of_le hε1 ▸ hy)),
      intervalIntegral.integral_add (intervalIntegrable_integral_right (by norm_num) hε1 hwy_on)
        (intervalIntegrable_integral_right (by norm_num) hε1 hwxx_on)]
    have h1 : ∫ y in ε..1, ∫ x in (-1 : ℝ)..1, heatKernel1D x y * wy x y =
        (- ∫ x in (-1 : ℝ)..1, heatKernel1D x ε * w x ε) -
          ∫ x in (-1 : ℝ)..1, ∫ y in ε..1,
            ((x ^ 2 / (4 * y ^ 2) - 1 / (2 * y)) * heatKernel1D x y) * w x y := by
      have hsub := intervalIntegral.integral_sub (hKe_on.neg.intervalIntegrable (-1) 1)
        (intervalIntegrable_integral_left (by norm_num) hε1 hKw_on)
      simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hsub
      rw [intervalIntegral_swap_continuous (by norm_num) hε1 hwy_on,
        intervalIntegral.integral_congr fun x hx ↦
          hibp_y (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hx)]
      exact hsub
    have h2 : ∫ y in ε..1, ∫ x in (-1 : ℝ)..1, heatKernel1D x y * wxx x y =
        ∫ x in (-1 : ℝ)..1, ∫ y in ε..1,
          ((x ^ 2 / (4 * y ^ 2) - 1 / (2 * y)) * heatKernel1D x y) * w x y := by
      rw [intervalIntegral.integral_congr (fun y hy ↦
        hibp_xx (hε0.trans_le (Set.uIcc_of_le hε1 ▸ hy).1)),
        intervalIntegral_swap_continuous (by norm_num) hε1 hKw_on]
    linarith [h1, h2]
  have hRHS : ∫ y in ε..1, ∫ x in (-1 : ℝ)..1,
      (heatKernel1D x y * wy x y + heatKernel1D x y * wxx x y) =
      ∫ y in ε..1, ∫ x in (-1 : ℝ)..1,
        (heatKernel1D x y * (cutoff1D x * cutoff1D y) * (vy x y + vxx x y) +
          boundaryKernel x y * v₀ x y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hy0 : 0 < y := hε0.trans_le (Set.uIcc_of_le hε1 ▸ hy).1
    have hKy := continuous_heatKernel1D_x hy0
    let f₁ : ℝ → ℝ := fun x ↦ heatKernel1D x y * (cutoff1D x * cutoff1D y) * (vy x y + vxx x y)
    let f₂ : ℝ → ℝ := fun x ↦ (2 * heatKernel1D x y * deriv cutoff1D x * cutoff1D y) * vx x y
    let f₃ : ℝ → ℝ := fun x ↦ (heatKernel1D x y * cutoff1D x * deriv cutoff1D y +
      heatKernel1D x y * deriv (deriv cutoff1D) x * cutoff1D y) * v₀ x y
    let f₄ : ℝ → ℝ := fun x ↦ (-2 * (((-x / (2 * y)) * heatKernel1D x y) * deriv cutoff1D x +
      heatKernel1D x y * deriv (deriv cutoff1D) x) * cutoff1D y) * v₀ x y
    have hf₁ : Continuous f₁ := by dsimp only [f₁]; fun_prop
    have hf₂ : Continuous f₂ := by dsimp only [f₂]; fun_prop
    have hf₃ : Continuous f₃ := by dsimp only [f₃]; fun_prop
    have hf₄ : Continuous f₄ := by dsimp only [f₄]; fun_prop
    have hf₁₂ : Continuous (fun x ↦ f₁ x + f₂ x) := hf₁.add hf₂
    have hf₄₃ : Continuous (fun x ↦ f₄ x + f₃ x) := hf₄.add hf₃
    rw [show (fun x ↦ heatKernel1D x y * wy x y + heatKernel1D x y * wxx x y) =
        fun x ↦ (f₁ x + f₂ x) + f₃ x by ext x; simp only [f₁, f₂, f₃, wy, wxx]; ring,
      intervalIntegral.integral_add (hf₁₂.intervalIntegrable (-1) 1)
        (hf₃.intervalIntegrable (-1) 1),
      intervalIntegral.integral_add (hf₁.intervalIntegrable (-1) 1) (hf₂.intervalIntegrable (-1) 1),
      hibp_vx hy0,
      show (fun x ↦ heatKernel1D x y * (cutoff1D x * cutoff1D y) * (vy x y + vxx x y) +
        boundaryKernel x y * v₀ x y) = fun x ↦ f₁ x + (f₄ x + f₃ x) by
          ext x; simp only [f₁, f₃, f₄, boundaryKernel]; ring,
      intervalIntegral.integral_add (hf₁.intervalIntegrable (-1) 1)
        (hf₄₃.intervalIntegrable (-1) 1),
      intervalIntegral.integral_add (hf₄.intervalIntegrable (-1) 1) (hf₃.intervalIntegrable (-1) 1),
      show ∫ x in (-1 : ℝ)..1, f₄ x =
        - ∫ x in (-1 : ℝ)..1, 2 * (((-x / (2 * y)) * heatKernel1D x y) * deriv cutoff1D x +
          heatKernel1D x y * deriv (deriv cutoff1D) x) * cutoff1D y * v₀ x y by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [f₄]; ring]
    ring
  simpa [w, mul_assoc] using show ∫ x in (-1 : ℝ)..1, heatKernel1D x ε * w x ε =
    - ∫ y in ε..1, ∫ x in (-1 : ℝ)..1,
      (heatKernel1D x y * (cutoff1D x * cutoff1D y) * (vy x y + vxx x y) +
        boundaryKernel x y * v₀ x y) by linarith [hLHS, hRHS]

private lemma lintegral_heatKernel1D_rpow_lt_top {p : ℝ} (hp1 : 1 < p) (hp3 : p < 3) :
    ∫⁻ z in Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      (ENNReal.ofReal (heatKernel1D z.1 z.2)) ^ p < ⊤ := by
  have hp0 : 0 ≤ p := by linarith
  have hmeas : Measurable (fun z : ℝ × ℝ ↦ (ENNReal.ofReal (heatKernel1D z.1 z.2)) ^ p) :=
    (ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        (by fun_prop) measurable_const)).pow_const p
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hmeas.aemeasurable]
  let C₀ : ℝ := (4 * Real.pi) ^ (-p / 2) * (4 * Real.pi / p) ^ (1 / 2 : ℝ)
  have hC₀ : 0 ≤ C₀ := by positivity
  have hslice (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      ∫⁻ x in Ioo (-1 : ℝ) 1, (ENNReal.ofReal (heatKernel1D x y)) ^ p ≤
        ENNReal.ofReal (C₀ * y ^ ((1 - p) / 2)) := by
    have hy0 : 0 < y := hy.1
    have heq (x : ℝ) : (ENNReal.ofReal (heatKernel1D x y)) ^ p =
        ENNReal.ofReal ((4 * Real.pi * y) ^ (-p / 2) * Real.exp (-(p / (4 * y)) * x ^ 2)) := by
      rw [heatKernel1D_eq_of_pos x hy0, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0,
        Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le,
        ← Real.rpow_mul (by positivity), ← Real.exp_mul]
      congr 1; ring_nf
    simp_rw [heq]
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_neg_mul_sq (by positivity)).const_mul _)
      (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)]
    congr 1
    rw [integral_const_mul, integral_gaussian (p / (4 * y)), Real.sqrt_eq_rpow,
      show Real.pi / (p / (4 * y)) = (4 * Real.pi / p) * y by field_simp,
      Real.mul_rpow (mul_nonneg (by norm_num) Real.pi_pos.le) hy0.le,
      Real.mul_rpow (div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hp0) hy0.le]
    calc ((4 * Real.pi) ^ (-p / 2) * y ^ (-p / 2)) *
          ((4 * Real.pi / p) ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ))
        = C₀ * (y ^ (-p / 2) * y ^ (1 / 2 : ℝ)) := by simp only [C₀]; ring
      _ = C₀ * y ^ ((1 - p) / 2) := by rw [← Real.rpow_add hy0]; congr 2; ring
  have hlint_on : IntegrableOn (fun y : ℝ ↦ y ^ ((1 - p) / 2)) (Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
  have hlint : ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (y ^ ((1 - p) / 2)) < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_) hlint_on.2
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hy.1.le _)]
  calc ∫⁻ y in Ioo (0 : ℝ) 1, ∫⁻ x in Ioo (-1 : ℝ) 1, (ENNReal.ofReal (heatKernel1D x y)) ^ p
      ≤ ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (C₀ * y ^ ((1 - p) / 2)) :=
          setLIntegral_mono' measurableSet_Ioo hslice
    _ = ENNReal.ofReal C₀ * ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (y ^ ((1 - p) / 2)) := by
          simp_rw [ENNReal.ofReal_mul hC₀]; rw [lintegral_const_mul _ (by fun_prop)]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlint

private lemma heatKernel1D_decay_of_ge_half {x y : ℝ} (hx : 1 / 2 ≤ |x|) (hx1 : |x| ≤ 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    heatKernel1D x y ≤ 16 ∧ |(-x / (2 * y)) * heatKernel1D x y| ≤ 256 := by
  let u := x ^ 2 / (4 * y)
  have hx2 : 1 / 4 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hu : 0 < u := by positivity
  have hxu : u⁻¹ ≤ 16 * y := by
    have hu_ge : 1 / (16 * y) ≤ u := by
      rw [show (1 / (16 * y) : ℝ) = (1 / 4) / (4 * y) by ring]
      exact div_le_div_of_nonneg_right hx2 (by positivity)
    simpa using one_div_le_one_div_of_le (by positivity) hu_ge
  have hpow : (4 * Real.pi * y) ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt y)⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      show 4 * Real.pi * y = (4 * Real.pi) * y by ring, Real.sqrt_mul (by positivity)]
    exact inv_anti₀ (Real.sqrt_pos.2 hy0) (le_mul_of_one_le_left (Real.sqrt_nonneg y)
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])))
  have hsq_le : Real.sqrt y ≤ 1 := Real.sqrt_le_one.2 hy1.le
  have hne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.2 hy0).ne'
  have hexp1 : Real.exp (-x ^ 2 / (4 * y)) ≤ 16 * y := by
    rw [neg_div, Real.exp_neg]
    have h1 := Real.pow_div_factorial_le_exp u hu.le 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    exact (inv_anti₀ hu h1).trans hxu
  refine ⟨by rw [heatKernel1D_eq_of_pos x hy0]; calc
      (4 * Real.pi * y) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * y))
        ≤ (Real.sqrt y)⁻¹ * (16 * y) := by gcongr
      _ = 16 * Real.sqrt y := by field_simp [hne]; rw [Real.sq_sqrt hy0.le]
      _ ≤ 16 := by nlinarith, ?_⟩
  have hexp2 : Real.exp (-x ^ 2 / (4 * y)) ≤ 512 * y ^ 2 := by
    rw [neg_div, Real.exp_neg]
    have h2 := Real.pow_div_factorial_le_exp u hu.le 2
    norm_num at h2
    have hinv : (Real.exp u)⁻¹ ≤ 2 / u ^ 2 := by
      simpa [div_eq_mul_inv] using inv_anti₀ (by positivity : 0 < u ^ 2 / 2) h2
    calc (Real.exp u)⁻¹ ≤ 2 * (u⁻¹) ^ 2 := by simpa [div_eq_mul_inv, inv_pow] using hinv
      _ ≤ 2 * (16 * y) ^ 2 := by gcongr
      _ = 512 * y ^ 2 := by ring
  rw [heatKernel1D_eq_of_pos x hy0, abs_mul, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < 2 * y),
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)]
  calc (|x| / (2 * y)) * ((4 * Real.pi * y) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * y)))
      ≤ (1 / (2 * y)) * ((Real.sqrt y)⁻¹ * (512 * y ^ 2)) := by gcongr
    _ = 256 * Real.sqrt y := by field_simp [hne, hy0.ne']; rw [Real.sq_sqrt hy0.le]; ring
    _ ≤ 256 := by nlinarith

private lemma abs_boundaryKernel_le :
    ∃ M_B : ℝ, 0 ≤ M_B ∧ ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      |boundaryKernel x y| ≤ M_B := by
  obtain ⟨M₁, M₂, _, _, hM₁, hM₂⟩ := cutoff1D_bounds
  refine ⟨600 * (M₁ + M₂), by positivity, fun x hx y hy ↦ ?_⟩
  unfold boundaryKernel
  by_cases h0 : |x| < 1 / 2 ∧ y < 1 / 2
  · simp only [deriv_cutoff1D_eq_zero_of_lt (by rw [abs_of_pos hy.1]; exact h0.2),
      deriv_cutoff1D_eq_zero_of_lt h0.1, deriv_deriv_cutoff1D_eq_zero_of_lt h0.1,
      mul_zero, zero_mul, sub_self, abs_zero]
    positivity
  · have hx1 : |x| < 1 := abs_lt.2 hx
    have ⟨hK_le, hKx_le⟩ : heatKernel1D x y ≤ 16 ∧ |(-x / (2 * y)) * heatKernel1D x y| ≤ 256 := by
      by_cases hyh : 1 / 2 ≤ y
      · rw [heatKernel1D_eq_of_pos x hy.1]
        have hK1 : (4 * Real.pi * y) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * y)) ≤ 1 :=
          le_trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg x)) (by positivity))))
            (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.pi_gt_three]) (by norm_num))
        refine ⟨hK1.trans (by norm_num), ?_⟩
        rw [abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * y),
          abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)]
        exact (mul_le_mul ((div_le_one (by positivity)).2 (by linarith)) hK1 (by positivity)
          (by norm_num : (0 : ℝ) ≤ 1)).trans (by norm_num)
      · exact heatKernel1D_decay_of_ge_half (not_lt.1 fun h ↦ h0 ⟨h, not_le.1 hyh⟩)
          hx1.le hy.1 hy.2
    have hχ_bdd (t : ℝ) : |cutoff1D t| ≤ 1 := by
      rw [abs_of_nonneg (cutoff1D.nonneg' t)]; exact cutoff1D.le_one
    have hK0 : |heatKernel1D x y| ≤ 16 := by rwa [abs_of_nonneg (heatKernel1D_nonneg x y)]
    have h1 : |heatKernel1D x y * cutoff1D x * deriv cutoff1D y| ≤ 16 * M₁ := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul hK0 (hχ_bdd x) (abs_nonneg _) (by norm_num)) (hM₁ y)
        (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have h2 : |2 * ((-x / (2 * y)) * heatKernel1D x y) * deriv cutoff1D x * cutoff1D y| ≤
        512 * M₁ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hKx_le, hM₁ x, hχ_bdd y, abs_nonneg (deriv cutoff1D x), abs_nonneg (cutoff1D y),
        mul_le_mul hKx_le (hM₁ x) (abs_nonneg _) (by norm_num)]
    have h3 : |heatKernel1D x y * deriv (deriv cutoff1D) x * cutoff1D y| ≤ 16 * M₂ := by
      rw [abs_mul, abs_mul]
      nlinarith [hK0, hM₂ x, hχ_bdd y, abs_nonneg (deriv (deriv cutoff1D) x),
        abs_nonneg (cutoff1D y), mul_le_mul hK0 (hM₂ x) (abs_nonneg _) (by norm_num)]
    linarith [(abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)]

private lemma continuous_memLp_ball {g : E₂ → ℝ} (hg : Continuous g) (z₀ : E₂) (q : ℝ) :
    MemLp g (ENNReal.ofReal q) (volume.restrict (ball z₀ 2)) := by
  have : IsFiniteMeasure (volume.restrict (ball z₀ 2)) := ⟨by simpa using measure_ball_lt_top⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ 2).bddAbove_image hg.norm.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable M (ae_restrict_of_forall_mem measurableSet_ball
    fun z hz ↦ hM ⟨z, ball_subset_closedBall hz, rfl⟩)

private lemma lintegral_rpow_pullback_le {z₀ : E₂} {q : ℝ} (hq : 0 < q)
    {g : E₂ → ℝ} (hg : Continuous g) :
    (∫⁻ p in Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        (ENNReal.ofReal |g (z₀ + toE₂Equiv p)|) ^ q) ^ (1 / q) ≤
      eLpNorm g (ENNReal.ofReal q) (volume.restrict (ball z₀ 2)) := by
  let e : ℝ × ℝ ≃ᵐ E₂ := toE₂Equiv.trans (MeasurableEquiv.addLeft z₀)
  have hmp : MeasurePreserving e volume volume :=
    (measurePreserving_add_left volume z₀).comp measurePreserving_toE₂Equiv
  have hsub : Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ e ⁻¹' ball z₀ 2 := fun p hp ↦ by
    rw [mem_preimage, show e p = z₀ + toE₂Equiv p from rfl, mem_ball, dist_self_add_left]
    exact norm_toE₂Equiv_lt_two (abs_lt.2 hp.1) (abs_lt.2 ⟨by linarith [hp.2.1], hp.2.2⟩)
  have h1 := eLpNorm_mono_measure (fun p : ℝ × ℝ ↦ g (e p))
    (Measure.restrict_mono (μ := volume) hsub le_rfl) (p := ENNReal.ofReal q)
  have h2 := eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
    (hmp.restrict_preimage_emb e.measurableEmbedding (ball z₀ 2)) (p := ENNReal.ofReal q)
  have hgc : Continuous (fun p : ℝ × ℝ ↦ g (e p)) :=
    hg.comp (continuous_const.add continuous_toE₂Equiv)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hq)
    ENNReal.ofReal_ne_top hgc.aestronglyMeasurable] at h1
  simpa [ENNReal.toReal_ofReal hq.le, Real.eNorm_eq_ofReal_abs, e] using h1.trans_eq h2

private lemma lintegral_mul_pullback_le {K : ℝ × ℝ → ℝ≥0∞}
    (hK : AEMeasurable K (volume.restrict (Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    {q q' : ℝ} (hqq' : q.HolderConjugate q') (hq0 : 0 < q) {g : E₂ → ℝ} (hg : Continuous g)
    (z₀ : E₂) :
    ∫⁻ p in Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, K p * ENNReal.ofReal |g (z₀ + toE₂Equiv p)| ≤
      (∫⁻ p in Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, K p ^ q') ^ (1 / q') *
        eLpNorm g (ENNReal.ofReal q) (volume.restrict (ball z₀ 2)) :=
  (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hqq'.symm hK (ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp
      (hg.comp (continuous_const.add continuous_toE₂Equiv)).measurable)).aemeasurable).trans
    (mul_le_mul' le_rfl (lintegral_rpow_pullback_le hq0 hg))

/-- **1D Heat-Kernel Morrey Estimate for `C^2` Functions**: for `3/2 < q`, there exists a constant
`C > 0` depending only on `q` such that every `C^2` function `v : E₂ → ℝ` satisfies the pointwise
bound `|v z₀| ≤ C * (‖v‖_{L^q(B_2(z₀))} + ‖v_{xx}‖_{L^q(B_2(z₀))} + ‖v_y‖_{L^q(B_2(z₀))})`
without involving the first derivative `v_x`. -/
theorem exists_abs_le_of_contDiff_two_aniso {q : ℝ} (hq : 3 / 2 < q) :
    ∃ C > 0, ∀ {v : E₂ → ℝ}, ContDiff ℝ 2 v → ∀ z₀ : E₂,
      |v z₀| ≤ C *
        (lpNorm v (ENNReal.ofReal q) (volume.restrict (ball z₀ 2)) +
         lpNorm (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w (EuclideanSpace.single 0 1)) z
           (EuclideanSpace.single 0 1)) (ENNReal.ofReal q) (volume.restrict (ball z₀ 2)) +
         lpNorm (fun z ↦ fderiv ℝ v z (EuclideanSpace.single 1 1))
           (ENNReal.ofReal q) (volume.restrict (ball z₀ 2))) := by
  have hq0 : 0 < q := by positivity
  let q' := q.conjExponent
  have hqq' : q.HolderConjugate q' := .conjExponent (by linarith)
  have hq'3 : q' < 3 := by
    have hinv : 1 / q + 1 / q' = 1 := by simpa using hqq'.one_div_add_one_div
    have hlt : 1 / q < 2 / 3 := by rw [div_lt_div_iff₀ hq0 (by norm_num)]; linarith
    have hgt : 1 / 3 < 1 / q' := by linarith
    rw [one_div, one_div] at hgt
    exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 3) hqq'.symm.pos).1 hgt
  let S : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  obtain ⟨M_B, _, hM_B⟩ := abs_boundaryKernel_le
  have hK_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (heatKernel1D p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop)
        measurable_const)
  have hB_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal |boundaryKernel p.1 p.2|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_boundaryKernel)
  have hB_lt : ∫⁻ z in S, (ENNReal.ofReal |boundaryKernel z.1 z.2|) ^ q' < ⊤ := by
    have hvol : volume S ≤ 2 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]; norm_num
    calc ∫⁻ z in S, (ENNReal.ofReal |boundaryKernel z.1 z.2|) ^ q'
        ≤ ∫⁻ _ in S, (ENNReal.ofReal M_B) ^ q' :=
            setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun z hz ↦
              ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hM_B z.1 hz.1 z.2 hz.2))
                hqq'.symm.nonneg
      _ = (ENNReal.ofReal M_B) ^ q' * volume S := setLIntegral_const S _
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hqq'.symm.nonneg
          ENNReal.ofReal_ne_top) (lt_of_le_of_lt hvol (by norm_num))
  let CK := (∫⁻ z in S, (ENNReal.ofReal (heatKernel1D z.1 z.2)) ^ q') ^ (1 / q')
  let CB := (∫⁻ z in S, (ENNReal.ofReal |boundaryKernel z.1 z.2|) ^ q') ^ (1 / q')
  have hCK_lt : CK < ⊤ := ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hqq'.symm.nonneg)
    (lintegral_heatKernel1D_rpow_lt_top hqq'.symm.lt hq'3).ne
  have hCB_lt : CB < ⊤ := ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hqq'.symm.nonneg)
    hB_lt.ne
  let C : ℝ := max CK.toReal CB.toReal + 1
  refine ⟨C, by positivity, fun {v} hv z₀ ↦ ?_⟩
  let v₀ : ℝ → ℝ → ℝ := fun x y ↦ v (z₀ + toE₂Equiv (x, y))
  let vxx : ℝ → ℝ → ℝ := fun x y ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w e₀) (z₀ + toE₂Equiv (x, y)) e₀
  let vy : ℝ → ℝ → ℝ := fun x y ↦ fderiv ℝ v (z₀ + toE₂Equiv (x, y)) e₁
  have hvxx_cont : Continuous (fun w ↦ fderiv ℝ (fun t ↦ fderiv ℝ v t e₀) w e₀) :=
    (contDiff_dir (n := 0) (contDiff_dir (n := 1) hv e₀) e₀).continuous
  have hvy_cont : Continuous (fun w ↦ fderiv ℝ v w e₁) := (contDiff_dir (n := 1) hv e₁).continuous
  have hv_loc := continuous_memLp_ball hv.continuous z₀ q
  have hvxx_loc := continuous_memLp_ball hvxx_cont z₀ q
  have hvy_loc := continuous_memLp_ball hvy_cont z₀ q
  let F : ℝ × ℝ → ℝ := fun p ↦
    heatKernel1D p.1 p.2 * (cutoff1D p.1 * cutoff1D p.2) * (vy p.1 p.2 + vxx p.1 p.2) +
      boundaryKernel p.1 p.2 * v₀ p.1 p.2
  have hv0_c : Continuous (fun p : ℝ × ℝ ↦ v₀ p.1 p.2) :=
    hv.continuous.comp (continuous_const.add continuous_toE₂Equiv)
  have hvxx_c : Continuous (fun p : ℝ × ℝ ↦ vxx p.1 p.2) :=
    hvxx_cont.comp (continuous_const.add continuous_toE₂Equiv)
  have hvy_c : Continuous (fun p : ℝ × ℝ ↦ vy p.1 p.2) :=
    hvy_cont.comp (continuous_const.add continuous_toE₂Equiv)
  have h_enn : ∫⁻ p in S, ENNReal.ofReal |F p| ≤
      CK * eLpNorm (fun w ↦ fderiv ℝ v w e₁) (ENNReal.ofReal q) (volume.restrict (ball z₀ 2)) +
      CK * eLpNorm (fun w ↦ fderiv ℝ (fun t ↦ fderiv ℝ v t e₀) w e₀) (ENNReal.ofReal q)
        (volume.restrict (ball z₀ 2)) +
      CB * eLpNorm v (ENNReal.ofReal q) (volume.restrict (ball z₀ 2)) := by
    have hpt_le (p : ℝ × ℝ) (_ : p ∈ S) : ENNReal.ofReal |F p| ≤
        ENNReal.ofReal (heatKernel1D p.1 p.2) * ENNReal.ofReal |vy p.1 p.2| +
        ENNReal.ofReal (heatKernel1D p.1 p.2) * ENNReal.ofReal |vxx p.1 p.2| +
        ENNReal.ofReal |boundaryKernel p.1 p.2| * ENNReal.ofReal |v₀ p.1 p.2| := by
      have h1 : |cutoff1D p.1 * cutoff1D p.2| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (cutoff1D.nonneg' _), abs_of_nonneg (cutoff1D.nonneg' _)]
        exact (mul_le_of_le_one_left (cutoff1D.nonneg' _) cutoff1D.le_one).trans cutoff1D.le_one
      have hterm1 : |heatKernel1D p.1 p.2 * (cutoff1D p.1 * cutoff1D p.2) *
          (vy p.1 p.2 + vxx p.1 p.2)| ≤
          heatKernel1D p.1 p.2 * (|vy p.1 p.2| + |vxx p.1 p.2|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (heatKernel1D_nonneg p.1 p.2)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (heatKernel1D_nonneg _ _))
          (abs_add_le _ _) (abs_nonneg _)
          (mul_nonneg (heatKernel1D_nonneg _ _) zero_le_one)).trans_eq (by rw [mul_one])
      have hF_le : |F p| ≤ heatKernel1D p.1 p.2 * |vy p.1 p.2| +
          heatKernel1D p.1 p.2 * |vxx p.1 p.2| + |boundaryKernel p.1 p.2| * |v₀ p.1 p.2| := by
        calc |F p| ≤ |heatKernel1D p.1 p.2 * (cutoff1D p.1 * cutoff1D p.2) *
                (vy p.1 p.2 + vxx p.1 p.2)| + |boundaryKernel p.1 p.2 * v₀ p.1 p.2| :=
              abs_add_le _ _
          _ ≤ heatKernel1D p.1 p.2 * (|vy p.1 p.2| + |vxx p.1 p.2|) +
                |boundaryKernel p.1 p.2| * |v₀ p.1 p.2| := add_le_add hterm1 (by rw [abs_mul])
          _ = _ := by ring
      refine (ENNReal.ofReal_le_ofReal hF_le).trans_eq ?_
      rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg (heatKernel1D_nonneg _ _) (abs_nonneg _))
            (mul_nonneg (heatKernel1D_nonneg _ _) (abs_nonneg _)))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        ENNReal.ofReal_add (mul_nonneg (heatKernel1D_nonneg _ _) (abs_nonneg _))
            (mul_nonneg (heatKernel1D_nonneg _ _) (abs_nonneg _)),
        ENNReal.ofReal_mul (heatKernel1D_nonneg _ _),
        ENNReal.ofReal_mul (heatKernel1D_nonneg _ _), ENNReal.ofReal_mul (abs_nonneg _)]
    have hm_y := hK_meas.mul (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp hvy_c.measurable))
    have hm_xx := hK_meas.mul (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp hvxx_c.measurable))
    refine (setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) hpt_le).trans ?_
    rw [lintegral_add_left (f := fun p : ℝ × ℝ ↦
        ENNReal.ofReal (heatKernel1D p.1 p.2) * ENNReal.ofReal |vy p.1 p.2| +
        ENNReal.ofReal (heatKernel1D p.1 p.2) * ENNReal.ofReal |vxx p.1 p.2|) (hm_y.add hm_xx),
      lintegral_add_left (f := fun p : ℝ × ℝ ↦
        ENNReal.ofReal (heatKernel1D p.1 p.2) * ENNReal.ofReal |vy p.1 p.2|) hm_y]
    exact add_le_add (add_le_add
      (lintegral_mul_pullback_le hK_meas.aemeasurable hqq' hq0 hvy_cont z₀)
      (lintegral_mul_pullback_le hK_meas.aemeasurable hqq' hq0 hvxx_cont z₀))
      (lintegral_mul_pullback_le hB_meas.aemeasurable hqq' hq0 hv.continuous z₀)
  have h_fin : (CK * eLpNorm (fun w ↦ fderiv ℝ v w e₁) (ENNReal.ofReal q)
        (volume.restrict (ball z₀ 2)) +
      CK * eLpNorm (fun w ↦ fderiv ℝ (fun t ↦ fderiv ℝ v t e₀) w e₀) (ENNReal.ofReal q)
        (volume.restrict (ball z₀ 2)) +
      CB * eLpNorm v (ENNReal.ofReal q) (volume.restrict (ball z₀ 2))) < ⊤ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top hCK_lt hvy_loc.eLpNorm_lt_top,
       ENNReal.mul_lt_top hCK_lt hvxx_loc.eLpNorm_lt_top⟩,
      ENNReal.mul_lt_top hCB_lt hv_loc.eLpNorm_lt_top⟩
  let N_sum : ℝ := lpNorm v (ENNReal.ofReal q) (volume.restrict (ball z₀ 2)) +
    lpNorm (fun w ↦ fderiv ℝ (fun t ↦ fderiv ℝ v t e₀) w e₀) (ENNReal.ofReal q)
      (volume.restrict (ball z₀ 2)) +
    lpNorm (fun w ↦ fderiv ℝ v w e₁) (ENNReal.ofReal q) (volume.restrict (ball z₀ 2))
  have h_eps (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
      |∫ x in (-1 : ℝ)..1, heatKernel1D x ε * (v₀ x ε * cutoff1D x * cutoff1D ε)| ≤ C * N_sum := by
    rw [aniso_ibp_heatKernel_identity hv z₀ hε0 hε1.le, abs_neg]
    have hK_on := (continuousOn_heatKernel1D hε0).mono
      fun p (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc ε 1) ↦ ⟨trivial, hp.2.1⟩
    have hχ0 := cutoff1D.continuous
    have hF_on : ContinuousOn F (Icc (-1 : ℝ) 1 ×ˢ Icc ε 1) :=
      ((hK_on.mul (by fun_prop)).mul (hvy_c.add hvxx_c).continuousOn).add
        ((continuousOn_boundaryKernel hε0).mul hv0_c.continuousOn)
    have hint_prod := continuousOn_to_integrable_prod hF_on
    have hint_set : IntegrableOn F (Ioc (-1 : ℝ) 1 ×ˢ Ioc ε 1) volume := by
      unfold IntegrableOn; rwa [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hS_ae : volume.restrict (Ioc (-1 : ℝ) 1 ×ˢ Ioc ε 1) ≤ volume.restrict S := by
      have hS_icc : volume.restrict S = volume.restrict (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
          Measure.restrict_congr_set Ioo_ae_eq_Icc, Measure.prod_restrict,
          ← Measure.prod_restrict, Measure.restrict_congr_set Ioo_ae_eq_Icc]
      rw [hS_icc]
      exact Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hε0.le))) le_rfl
    have h_abs_int : |∫ y in ε..1, ∫ x in (-1 : ℝ)..1, F (x, y)| ≤
        (∫⁻ p in S, ENNReal.ofReal |F p|).toReal := calc
      |∫ y in ε..1, ∫ x in (-1 : ℝ)..1, F (x, y)|
          = |∫ p in Ioc (-1 : ℝ) 1 ×ˢ Ioc ε 1, F p| := by
              rw [intervalIntegral.integral_of_le hε1.le]
              simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
              rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint_prod]
        _ ≤ ∫ p in Ioc (-1 : ℝ) 1 ×ˢ Ioc ε 1, |F p| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
        _ = (∫⁻ p in Ioc (-1 : ℝ) 1 ×ˢ Ioc ε 1, ENNReal.ofReal |F p|).toReal := by
              rw [← ofReal_integral_eq_lintegral_ofReal hint_set.abs
                (ae_of_all _ fun _ ↦ abs_nonneg _), ENNReal.toReal_ofReal (setIntegral_nonneg
                  (measurableSet_Ioc.prod measurableSet_Ioc) fun _ _ ↦ abs_nonneg _)]
        _ ≤ (∫⁻ p in S, ENNReal.ofReal |F p|).toReal :=
              ENNReal.toReal_mono (lt_of_le_of_lt h_enn h_fin).ne (lintegral_mono' hS_ae le_rfl)
    have h_real := ENNReal.toReal_mono h_fin.ne h_enn
    simp only [ENNReal.toReal_add (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top hCK_lt hvy_loc.eLpNorm_lt_top,
       ENNReal.mul_lt_top hCK_lt hvxx_loc.eLpNorm_lt_top⟩).ne
      (ENNReal.mul_lt_top hCB_lt hv_loc.eLpNorm_lt_top).ne,
      ENNReal.toReal_add (ENNReal.mul_lt_top hCK_lt hvy_loc.eLpNorm_lt_top).ne
        (ENNReal.mul_lt_top hCK_lt hvxx_loc.eLpNorm_lt_top).ne,
      ENNReal.toReal_mul, toReal_eLpNorm] at h_real
    have hCKC : CK.toReal ≤ C := (le_max_left _ _).trans (by linarith)
    have hCBC : CB.toReal ≤ C := (le_max_right _ _).trans (by linarith)
    have h_bound : CK.toReal * lpNorm (fun w ↦ fderiv ℝ v w e₁) (ENNReal.ofReal q)
          (volume.restrict (ball z₀ 2)) +
        CK.toReal * lpNorm (fun w ↦ fderiv ℝ (fun t ↦ fderiv ℝ v t e₀) w e₀)
          (ENNReal.ofReal q) (volume.restrict (ball z₀ 2)) +
        CB.toReal * lpNorm v (ENNReal.ofReal q) (volume.restrict (ball z₀ 2)) ≤ C * N_sum := by
      nlinarith [lpNorm_nonneg (f := v) (p := ENNReal.ofReal q) (μ := volume.restrict (ball z₀ 2)),
        lpNorm_nonneg (f := fun w ↦ fderiv ℝ (fun t ↦ fderiv ℝ v t e₀) w e₀)
          (p := ENNReal.ofReal q) (μ := volume.restrict (ball z₀ 2)),
        lpNorm_nonneg (f := fun w ↦ fderiv ℝ v w e₁) (p := ENNReal.ofReal q)
          (μ := volume.restrict (ball z₀ 2))]
    exact h_abs_int.trans (h_real.trans h_bound)
  have hw_cont : Continuous (Function.uncurry (fun x y ↦ v₀ x y * cutoff1D x * cutoff1D y)) :=
    ((hv.continuous.comp (continuous_const.add continuous_toE₂Equiv)).mul
      (cutoff1D.continuous.comp continuous_fst)).mul (cutoff1D.continuous.comp continuous_snd)
  have hlim := (tendsto_integral_heatKernel1D_mul hw_cont fun x y hx ↦ by
    simp [cutoff1D_eq_zero_of_le (show (3 / 4 : ℝ) ≤ |x| by linarith)]).abs
  rw [show |v₀ 0 0 * cutoff1D 0 * cutoff1D 0| = |v z₀| by
    simp [v₀, show toE₂Equiv (0, 0) = 0 by simp [toE₂Equiv_apply],
      cutoff1D.one_of_mem_closedBall (mem_closedBall_self cutoff1D.rIn_pos.le)]] at hlim
  exact le_of_tendsto hlim
    (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ h_eps ε hε.1 hε.2)

end HeatKernelMorrey

end TauCeti
