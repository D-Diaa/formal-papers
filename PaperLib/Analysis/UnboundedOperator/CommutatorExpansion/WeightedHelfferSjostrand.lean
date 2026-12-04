/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.CommutatorExpansion.ScalarHelfferSjostrand
public import PaperLib.Analysis.UnboundedOperator.CommutatorExpansion.WeightedAlmostAnalytic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Helffer–Sjöstrand Representation and Cutoff Stability

This module proves the weighted iterated-resolvent Helffer–Sjöstrand representation on `ℝ × ℝ`
using `HelfferSjostrand.weightedAlmostAnalyticExt`, establishes affine-rescaled and real-valued
forms, and proves cutoff-approximation stability and uniform derivative boundedness for
non-compactly supported smooth symbols with Japanese-bracket `L^1` derivative decay.

## Main declarations

* `HelfferSjostrand.weighted_helfferSjostrand_pow`, `HelfferSjostrand.weighted_helfferSjostrand`,
  `HelfferSjostrand.weighted_helfferSjostrand_rescaled_pow`,
  `HelfferSjostrand.weighted_helfferSjostrand_ofReal_rescaled_pow`: weighted Helffer–Sjöstrand
  iterated-resolvent identities on `ℝ × ℝ` and their affinely rescaled and real-valued forms.
* `HelfferSjostrand.hasCompactSupport_hsCutoff`: compact support of the standard smooth cutoff
  `hsCutoff` in `[-2, 2]`.
* `HelfferSjostrand.integrable_japScalar_zpow_neg_two_mul_of_bounded`,
  `HelfferSjostrand.exists_bound_iteratedDeriv_of_integrable_japScalar`: `⟨x⟩^{-2}` integrability
  of bounded continuous functions and uniform boundedness of derivatives `1 ≤ k ≤ n + 1`.
* `HelfferSjostrand.tendsto_integral_norm_dbarWeightedAlmostAnalyticExt_cutoff_sub_general`,
  `HelfferSjostrand.tendsto_integral_norm_dbarWeightedAlmostAnalyticExt_cutoff_sub`,
  `HelfferSjostrand.tendsto_integral_norm_dbarWeightedAlmostAnalyticExt_hsCutoff_sub`: convergence
  to `0` of weighted $\partial_{\bar{z}}$ remainder integrals under spatial cutoff `R → ∞`.
* `HelfferSjostrand.exists_uniform_bound_iteratedDeriv_hsCutoff_mul_real`,
  `HelfferSjostrand.tendsto_iteratedDeriv_hsCutoff_mul_real`: uniform derivative bounds and
  pointwise convergence as `R → ∞` for real cutoff approximations `x ↦ f x * hsCutoff (x / R)`.

## Source correspondence

* W. Hunziker and I. M. Sigal (2000), *Time-dependent scattering theory of $n$-body quantum
  systems*, Rev. Math. Phys. 12(8), 1033–1084, Appendix B.
* E. B. Davies (1995), *Spectral Theory and Differential Operators*, Cambridge Univ. Press, §2.2.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

namespace HelfferSjostrand

section WeightedHelfferSjostrand

private lemma continuous_sum_range_whs {α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {n : ℕ} {f : ℕ → α → E}
    (hf : ∀ j, j < n → Continuous (f j)) :
    Continuous (fun x ↦ ∑ j ∈ Finset.range n, f j x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf n (Nat.lt_succ_self n))

private lemma continuous_almostAnalyticExt_whs {m : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f) :
    Continuous (Function.uncurry (almostAnalyticExt m f)) := by
  rw [show Function.uncurry (almostAnalyticExt m f) = fun p : ℝ × ℝ ↦
      (hsCutoff p.2 : ℂ) * ∑ j ∈ Finset.range (m + 1),
        (I * (p.2 : ℂ)) ^ j / (Nat.factorial j : ℂ) * iteratedDeriv j f p.1 from
    funext fun p ↦ almostAnalyticExt_def m f p.1 p.2]
  refine (Complex.continuous_ofReal.comp (hsCutoff_continuous.comp continuous_snd)).mul
    (continuous_sum_range_whs fun j hj ↦ ?_)
  have hc := hf.continuous_iteratedDeriv j
    (Nat.cast_le.mpr ((Nat.lt_succ_iff.mp hj).trans (Nat.le_succ m)))
  exact (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow j).div_const
    _).mul (hc.comp continuous_fst)

private lemma intervalIntegral_swap_of_continuousOn_w {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℂ} (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, F (x, y)) = ∫ y in c..d, ∫ x in a..b, F (x, y) := by
  have hint : Integrable (Function.uncurry (Function.curry F))
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simpa only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    Function.curry_apply] using MeasureTheory.integral_integral_swap hint

private lemma continuousOn_rect_inv_pow (p : ℕ) (lam A a b : ℝ) (hab0 : 0 < a ∨ b < 0) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ p)
      (Set.Icc (-A) A ×ˢ Set.Icc a b) := by
  refine ContinuousOn.pow (ContinuousOn.inv₀ ?_ fun q hq h0 ↦ ?_) p
  · exact (((Complex.continuous_ofReal.comp continuous_fst).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).sub
      continuous_const).continuousOn
  · have him : q.2 = 0 := by simpa using congrArg Complex.im h0
    rcases hab0 with ha | hb <;> linarith [hq.2.1, hq.2.2, him]

private lemma rect_integral_dbar_div_pow_eq_zero (p : ℕ) (g gx gy : ℝ → ℝ → ℂ)
    (hg_cont : Continuous (Function.uncurry g))
    (hgx_cont : Continuous (Function.uncurry gx))
    (hgy_cont : Continuous (Function.uncurry gy))
    (hg_fst : ∀ x y : ℝ, HasDerivAt (fun t : ℝ ↦ g t y) (gx x y) x)
    (hg_snd : ∀ x y : ℝ, HasDerivAt (fun t : ℝ ↦ g x t) (gy x y) y)
    (lam A a b : ℝ) (hA : 0 ≤ A) (hab : a ≤ b) (hab0 : 0 < a ∨ b < 0)
    (hsupp_x : ∀ y ∈ Set.Icc a b, g (-A) y = 0 ∧ g A y = 0)
    (hsupp_y : ∀ x ∈ Set.Icc (-A) A, g x a = 0 ∧ g x b = 0) :
    (∫ x in -A..A, ∫ y in a..b,
      (gx x y + I * gy x y) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1)) = 0 := by
  have hleA : -A ≤ A := by linarith
  have hden_ne : ∀ q ∈ Set.Icc (-A) A ×ˢ Set.Icc a b,
      (q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ) ≠ 0 := fun q hq h0 ↦ by
    have him : q.2 = 0 := by simpa using congrArg Complex.im h0
    rcases hab0 with ha | hb <;> linarith [hq.2.1, hq.2.2, him]
  let F1 : ℝ → ℝ → ℂ := fun x y ↦
    gx x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) -
      ((p + 1 : ℕ) : ℂ) * g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2)
  let F2 : ℝ → ℝ → ℂ := fun x y ↦
    I * gy x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) +
      ((p + 1 : ℕ) : ℂ) * g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2)
  have hc1 : ContinuousOn (Function.uncurry F1) (Set.Icc (-A) A ×ˢ Set.Icc a b) :=
    (hgx_cont.continuousOn.mul (continuousOn_rect_inv_pow (p + 1) lam A a b hab0)).sub
      ((continuous_const.continuousOn.mul hg_cont.continuousOn).mul
        (continuousOn_rect_inv_pow (p + 2) lam A a b hab0))
  have hc2 : ContinuousOn (Function.uncurry F2) (Set.Icc (-A) A ×ˢ Set.Icc a b) :=
    ((continuous_const.continuousOn.mul hgy_cont.continuousOn).mul
      (continuousOn_rect_inv_pow (p + 1) lam A a b hab0)).add
      ((continuous_const.continuousOn.mul hg_cont.continuousOn).mul
        (continuousOn_rect_inv_pow (p + 2) lam A a b hab0))
  have hsplit : ∀ x y : ℝ,
      (gx x y + I * gy x y) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) =
        F1 x y + F2 x y := fun x y ↦ by dsimp only [F1, F2]; ring
  have hFub1 := intervalIntegral_swap_of_continuousOn_w hleA hab
    ((hc1.add hc2).congr fun q _ ↦ by
      simp only [Pi.add_apply]
      exact hsplit q.1 q.2)
  have hslice1 : ∀ y ∈ Set.Icc a b, IntervalIntegrable (fun x : ℝ ↦ F1 x y) volume (-A) A :=
    fun y hy ↦ (Set.uIcc_of_le hleA ▸ (hc1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, hy⟩).integrableOn_Icc).intervalIntegrable
  have hslice2 : ∀ y ∈ Set.Icc a b, IntervalIntegrable (fun x : ℝ ↦ F2 x y) volume (-A) A :=
    fun y hy ↦ (Set.uIcc_of_le hleA ▸ (hc2.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, hy⟩).integrableOn_Icc).intervalIntegrable
  have hx0 : ∀ y ∈ Set.Icc a b, (∫ x in -A..A, F1 x y) = 0 := fun y hy ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -A) (b := A)
      (f := fun x : ℝ ↦ g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
      (fun x hx ↦ ?_) (hslice1 y hy)
    · rw [(hsupp_x y hy).1, (hsupp_x y hy).2] at hftc; simpa using hftc
    · rw [Set.uIcc_of_le hleA] at hx
      have hden : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + I * (y : ℂ) - (lam : ℂ)) 1 x := by
        simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).add_const
          (I * (y : ℂ))).sub_const (lam : ℂ)
      have hpow : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
          (((p + 1 : ℕ) : ℂ) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ p *
            (-(1 : ℂ) / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ)) ^ 2)) x :=
        (hden.inv (hden_ne (x, y) ⟨hx, hy⟩)).pow (p + 1)
      convert (hg_fst x y).mul hpow using 1
      dsimp only [F1]; rw [neg_div, one_div, ← inv_pow]; ring
  have houter : (∫ y in a..b, ∫ x in -A..A,
        (gx x y + I * gy x y) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1)) =
      ∫ y in a..b, ∫ x in -A..A, F2 x y := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hab] at hy
    rw [intervalIntegral.integral_congr (fun x _ ↦ hsplit x y),
      intervalIntegral.integral_add (hslice1 y hy) (hslice2 y hy), hx0 y hy, zero_add]
  have hFub2 := intervalIntegral_swap_of_continuousOn_w hab hleA
    (F := fun q : ℝ × ℝ ↦ F2 q.2 q.1)
    (hc2.comp continuous_swap.continuousOn fun q hq ↦ ⟨hq.2, hq.1⟩)
  rw [hFub1, houter, hFub2]
  refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
  rw [Set.uIcc_of_le hleA] at hx
  have hslice_y : IntervalIntegrable (fun y : ℝ ↦ F2 x y) volume a b :=
    (Set.uIcc_of_le hab ▸ (hc2.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ ⟨hx, hy⟩).integrableOn_Icc).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ ↦ I * g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
    (fun y hy ↦ ?_) hslice_y
  · rw [(hsupp_y x hx).1, (hsupp_y x hx).2] at hftc; simpa using hftc
  · rw [Set.uIcc_of_le hab] at hy
    have hden : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + I * (t : ℂ) - (lam : ℂ)) I y := by
      have ht : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I y := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).const_mul I
      simpa using ((hasDerivAt_const y (x : ℂ)).add ht).sub_const (lam : ℂ)
    have hpow : HasDerivAt (fun t : ℝ ↦ ((x : ℂ) + I * (t : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
        (((p + 1 : ℕ) : ℂ) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ p *
          (-I / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ)) ^ 2)) y :=
      (hden.inv (hden_ne (x, y) ⟨hx, hy⟩)).pow (p + 1)
    convert ((hg_snd x y).const_mul I).mul hpow using 1
    dsimp only [F2]; rw [neg_div, div_eq_mul_inv, ← inv_pow]
    linear_combination (((p + 1 : ℕ) : ℂ) * g x y *
      ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2)) * Complex.I_mul_I

private lemma exists_radius_tsupport_subset_Icc {f : ℝ → ℂ} (hsupp : HasCompactSupport f)
    (lam : ℝ) :
    ∃ R : ℝ, 0 < R ∧ |lam| ≤ R ∧ tsupport f ⊆ Set.Icc (-R) R := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max (max R₀ |lam|) 1, by positivity,
    (le_max_right R₀ |lam|).trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx0 : |x| ≤ R₀ := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR₀ hx
  exact abs_le.mp (hx0.trans ((le_max_left R₀ |lam|).trans (le_max_left _ _)))

private lemma integral_prod_dbarWeighted_sub_dbar_div_pow_eq_zero {m k : ℕ} (hkm : k + 1 ≤ m)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f) (hsupp : HasCompactSupport f) (lam : ℝ) :
    ∫ q : ℝ × ℝ,
      (dbarWeightedAlmostAnalyticExt m f q.1 q.2 - dbarAlmostAnalyticExt m f q.1 q.2) *
        ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1) ∂(volume.prod volume) = 0 := by
  obtain ⟨R, _, _, hsuppR⟩ := exists_radius_tsupport_subset_Icc hsupp lam
  let A : ℝ := R + 1
  let Y : ℝ := 2 * japScalar A + 1
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hY_gt2 : 2 < Y := by dsimp [Y]; linarith [one_le_japScalar A]
  have hY_pos : 0 < Y := by linarith
  have hleA : -A ≤ A := by linarith
  let g : ℝ → ℝ → ℂ := fun x y ↦ weightedAlmostAnalyticExt m f x y - almostAnalyticExt m f x y
  let gx : ℝ → ℝ → ℂ := fun x y ↦ dxWeightedAlmostAnalyticExt m f x y - dxAlmostAnalyticExt m f x y
  let gy : ℝ → ℝ → ℂ := fun x y ↦ dyWeightedAlmostAnalyticExt m f x y - dyAlmostAnalyticExt m f x y
  have hsupp_x : ∀ y : ℝ, g (-A) y = 0 ∧ g A y = 0 := fun y ↦ by
    have hx1 : -A ∉ tsupport f := fun hx ↦ by linarith [(hsuppR hx).1]
    have hx2 : A ∉ tsupport f := fun hx ↦ by linarith [(hsuppR hx).2]
    exact ⟨by simp [g, weightedAlmostAnalyticExt_eq_zero_of_notMem_tsupport m hx1,
        almostAnalyticExt_eq_zero_of_notMem_tsupport m hx1],
      by simp [g, weightedAlmostAnalyticExt_eq_zero_of_notMem_tsupport m hx2,
        almostAnalyticExt_eq_zero_of_notMem_tsupport m hx2]⟩
  have hg_zero_Y : ∀ x ∈ Set.Icc (-A) A, g x (-Y) = 0 ∧ g x Y = 0 := fun x hx ↦ by
    have hj_le : japScalar x ≤ japScalar A :=
      japScalar_mono_of_abs_le ((abs_le.mpr hx).trans (le_abs_self A))
    have hYj : 2 * japScalar x ≤ Y := by dsimp [Y]; linarith
    have hYj_n : 2 * japScalar x ≤ |-Y| := by rw [abs_neg, abs_of_pos hY_pos]; exact hYj
    have hYj_p : 2 * japScalar x ≤ |Y| := by rw [abs_of_pos hY_pos]; exact hYj
    have hY2_n : 2 ≤ |-Y| := by rw [abs_neg, abs_of_pos hY_pos]; linarith
    have hY2_p : 2 ≤ |Y| := by rw [abs_of_pos hY_pos]; linarith
    exact ⟨by simp [g, weightedAlmostAnalyticExt_eq_zero_of_two_japScalar_le_abs m f x hYj_n,
        almostAnalyticExt_eq_zero_of_two_le_abs m f x hY2_n],
      by simp [g, weightedAlmostAnalyticExt_eq_zero_of_two_japScalar_le_abs m f x hYj_p,
        almostAnalyticExt_eq_zero_of_two_le_abs m f x hY2_p]⟩
  have hg_half : ∀ x : ℝ, g x (-(1 / 2 : ℝ)) = 0 ∧ g x (1 / 2 : ℝ) = 0 := fun x ↦
    ⟨sub_eq_zero.mpr (weightedAlmostAnalyticExt_eq_almostAnalyticExt_of_abs_le_one m f x
        (by norm_num)),
      sub_eq_zero.mpr (weightedAlmostAnalyticExt_eq_almostAnalyticExt_of_abs_le_one m f x
        (by norm_num))⟩
  have hrect : ∀ a b : ℝ, a ≤ b → (0 < a ∨ b < 0) →
      (∀ x ∈ Set.Icc (-A) A, g x a = 0 ∧ g x b = 0) →
      (∫ x in -A..A, ∫ y in a..b,
        (gx x y + I * gy x y) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1)) = 0 :=
    fun a b hab hab0 hsy ↦ rect_integral_dbar_div_pow_eq_zero k g gx gy
      ((continuous_weightedAlmostAnalyticExt hf).sub (continuous_almostAnalyticExt_whs hf))
      ((continuous_dxWeightedAlmostAnalyticExt hf).sub (continuous_dxAlmostAnalyticExt hf))
      ((continuous_dyWeightedAlmostAnalyticExt hf).sub (continuous_dyAlmostAnalyticExt hf))
      (fun x y ↦ (hasDerivAt_weightedAlmostAnalyticExt_fst hf x y).sub
        (hasDerivAt_almostAnalyticExt_fst hf x y))
      (fun x y ↦ (hasDerivAt_weightedAlmostAnalyticExt_snd m f x y).sub
        (hasDerivAt_almostAnalyticExt_snd m f x y))
      lam A a b hA_pos.le hab hab0 (fun y _ ↦ hsupp_x y) hsy
  let H : ℝ → ℝ → ℂ := fun x y ↦
    (dbarWeightedAlmostAnalyticExt m f x y - dbarAlmostAnalyticExt m f x y) *
      ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1)
  have hH_int : Integrable (Function.uncurry H) ((volume : Measure ℝ).prod volume) :=
    ((integrable_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport hkm hf hsupp
        lam).sub (integrable_dbarAlmostAnalyticExt_div_pow hkm hf hsupp lam)).congr
      (Filter.Eventually.of_forall fun q ↦ by dsimp [H, Function.uncurry]; ring)
  have hH_zero_x : ∀ x y : ℝ, x ∉ Set.Icc (-A) A → H x y = 0 := fun x y hx ↦ by
    have hxn : x ∉ tsupport f := fun h ↦ hx ⟨by linarith [(hsuppR h).1], by linarith [(hsuppR h).2]⟩
    simp [H, dbarWeightedAlmostAnalyticExt_eq_zero_of_notMem_tsupport m hxn,
      dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport m hxn]
  have hH_zero_y : ∀ x ∈ Set.Icc (-A) A, ∀ y : ℝ,
      y ∉ Set.Icc (-Y) (-(1 / 2 : ℝ)) ∪ Set.Icc (1 / 2 : ℝ) Y → H x y = 0 := fun x hx y hy ↦ by
    by_cases hy1 : |y| < 1
    · simp [H, dbarWeightedAlmostAnalyticExt_eq_dbarAlmostAnalyticExt_of_abs_lt_one m f x hy1]
    · have hy_ge1 : 1 ≤ |y| := not_lt.mp hy1
      have hy_gtY : Y < |y| := by
        by_contra hle
        rcases le_or_gt 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0] at hy_ge1 hle; exact hy (Or.inr ⟨by linarith, not_lt.mp hle⟩)
        · rw [abs_of_neg hy0] at hy_ge1 hle; exact hy (Or.inl ⟨by linarith, by linarith⟩)
      have hj_le : japScalar x ≤ japScalar A :=
        japScalar_mono_of_abs_le ((abs_le.mpr hx).trans (le_abs_self A))
      have hYj : 2 * japScalar x ≤ |y| := by dsimp [Y] at hy_gtY; linarith
      simp [H, dbarWeightedAlmostAnalyticExt_eq_zero_of_two_japScalar_le_abs m f x hYj,
        dbarAlmostAnalyticExt_eq_zero_of_two_lt_abs m f x (lt_trans hY_gt2 hy_gtY)]
  have hHy_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ H x y) volume := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (-A) A
    · have hcont : ∀ (a b : ℝ), (0 < a ∨ b < 0) →
          ContinuousOn (fun y : ℝ ↦ H x y) (Set.Icc a b) := fun a b hab0 ↦
        ((continuous_dbarWeightedAlmostAnalyticExt_snd m f x).continuousOn.sub
          ((continuous_dbarAlmostAnalyticExt hf).comp
            (continuous_const.prodMk continuous_id)).continuousOn).mul
          ((continuousOn_rect_inv_pow (k + 1) lam A a b hab0).comp
            (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx, hy⟩)
      exact (integrableOn_iff_integrable_of_support_subset fun y hy ↦
        by_contra fun hnot ↦ hy (hH_zero_y x hx y hnot)).mp
        ((hcont (-Y) (-(1 / 2 : ℝ)) (Or.inr (by norm_num))).integrableOn_Icc.union
          (hcont (1 / 2 : ℝ) Y (Or.inl (by norm_num))).integrableOn_Icc)
    · simp only [show (fun y : ℝ ↦ H x y) = fun _ ↦ 0 from funext fun y ↦ hH_zero_x x y hx]
      exact integrable_zero _ _ _
  have hint_x_rect : ∀ (a b : ℝ), a ≤ b → (0 < a ∨ b < 0) →
      IntervalIntegrable (fun x : ℝ ↦ ∫ y in a..b, H x y) volume (-A) A := fun a b hab hab0 ↦ by
    have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ H q.1 q.2) (Set.Icc (-A) A ×ˢ Set.Icc a b) :=
      ((continuous_dbarWeightedAlmostAnalyticExt hf).continuousOn.sub
        (continuous_dbarAlmostAnalyticExt hf).continuousOn).mul
        (continuousOn_rect_inv_pow (k + 1) lam A a b hab0)
    have hint_prod : Integrable (Function.uncurry H)
        ((volume.restrict (Set.Icc (-A) A)).prod (volume.restrict (Set.Icc a b))) := by
      rw [Measure.prod_restrict]
      exact hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hint_Icc : IntegrableOn (fun x : ℝ ↦ ∫ y in a..b, H x y) (Set.Icc (-A) A) volume := by
      change Integrable _ _
      simpa only [Function.uncurry_apply_pair, intervalIntegral.integral_of_le hab,
        ← integral_Icc_eq_integral_Ioc] using hint_prod.integral_prod_left
    exact (Set.uIcc_of_le hleA ▸ hint_Icc).intervalIntegrable
  have hH_prod : (∫ q : ℝ × ℝ, H q.1 q.2 ∂(volume.prod volume)) = ∫ x : ℝ, ∫ y : ℝ, H x y :=
    MeasureTheory.integral_prod _ hH_int
  have houter_eq : (∫ x : ℝ, ∫ y : ℝ, H x y) = ∫ x in -A..A, ∫ y : ℝ, H x y := by
    rw [intervalIntegral.integral_of_le hleA, ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      by simp [hH_zero_x x _ hx]).symm
  have hsplit_rect : (∫ x in -A..A, ∫ y : ℝ, H x y) =
      (∫ x in -A..A, ∫ y in -Y..-(1 / 2 : ℝ), H x y) +
        (∫ x in -A..A, ∫ y in (1 / 2 : ℝ)..Y, H x y) := by
    rw [← intervalIntegral.integral_add
      (hint_x_rect (-Y) (-(1 / 2 : ℝ)) (by linarith) (Or.inr (by norm_num)))
      (hint_x_rect (1 / 2 : ℝ) Y (by linarith) (Or.inl (by norm_num)))]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hleA] at hx
    have hdisj : Disjoint (Set.Icc (-Y) (-(1 / 2 : ℝ))) (Set.Icc (1 / 2 : ℝ) Y) :=
      Set.disjoint_left.mpr fun y h1 h2 ↦ by linarith [h1.2, h2.1]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hH_zero_y x hx),
      setIntegral_union hdisj measurableSet_Icc (hHy_int x).integrableOn (hHy_int x).integrableOn,
      integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by linarith)]
  have hgx_gy : ∀ x y : ℝ,
      (gx x y + I * gy x y) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1) = 2 * H x y :=
    fun x y ↦ by
      linear_combination ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1) *
        ((two_mul_dbarWeightedAlmostAnalyticExt_eq m f x y).symm -
          (two_mul_dbarAlmostAnalyticExt_eq m f x y).symm)
  have h2int : 2 * (∫ q : ℝ × ℝ, H q.1 q.2 ∂(volume.prod volume)) = 0 := by
    rw [hH_prod, houter_eq, hsplit_rect, mul_add]
    have hrew : ∀ (a b : ℝ),
        (2 * ∫ x in -A..A, ∫ y in a..b, H x y) =
        ∫ x in -A..A, ∫ y in a..b,
          (gx x y + I * gy x y) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1) := fun a b ↦ by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ (hgx_gy x y).symm
    rw [hrew (-Y) (-(1 / 2 : ℝ)), hrew (1 / 2 : ℝ) Y,
      hrect (-Y) (-(1 / 2 : ℝ)) (by linarith) (Or.inr (by norm_num))
        (fun x hx ↦ ⟨(hg_zero_Y x hx).1, (hg_half x).1⟩),
      hrect (1 / 2 : ℝ) Y (by linarith) (Or.inl (by norm_num))
        (fun x hx ↦ ⟨(hg_half x).2, (hg_zero_Y x hx).2⟩), add_zero]
  exact (mul_eq_zero.mp h2int).resolve_left (by norm_num)

/-- Weighted iterated-resolvent Helffer–Sjöstrand identity: for `k + 1 ≤ m` and
`f ∈ C_c^{m+1}(ℝ, ℂ)`, `-(1 / π) ∫_{ℝ×ℝ} ∂_z̄ f̃_m^w(x, y) (x + iy - λ)^{-(k+1)} =
(k!)⁻¹ f^{(k)}(λ)`. -/
theorem weighted_helfferSjostrand_pow {m k : ℕ} (hkm : k + 1 ≤ m) {f : ℝ → ℂ}
    (hf : ContDiff ℝ (m + 1) f) (hsupp : HasCompactSupport f) (lam : ℝ) :
    -(1 / (Real.pi : ℂ)) * ∫ q : ℝ × ℝ,
        dbarWeightedAlmostAnalyticExt m f q.1 q.2 *
          ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1) ∂(volume.prod volume) =
      (Nat.factorial k : ℂ)⁻¹ * iteratedDeriv k f lam := by
  have h1 := integrable_dbarWeightedAlmostAnalyticExt_mul_inv_pow_of_hasCompactSupport hkm hf
    hsupp lam
  have h2 : Integrable (fun q : ℝ × ℝ ↦ dbarAlmostAnalyticExt m f q.1 q.2 *
      ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1)) ((volume : Measure ℝ).prod volume) :=
    integrable_dbarAlmostAnalyticExt_div_pow hkm hf hsupp lam
  have hsub_int :
      (∫ q : ℝ × ℝ, dbarWeightedAlmostAnalyticExt m f q.1 q.2 *
          ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1) ∂(volume.prod volume)) -
      (∫ q : ℝ × ℝ, dbarAlmostAnalyticExt m f q.1 q.2 *
          ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1) ∂(volume.prod volume)) = 0 := by
    rw [← integral_sub h1 h2]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (sub_mul _ _ _).symm)).trans
      (integral_prod_dbarWeighted_sub_dbar_div_pow_eq_zero hkm hf hsupp lam)
  rw [sub_eq_zero.mp hsub_int, MeasureTheory.integral_prod _ h2]
  exact scalar_helfferSjostrand_pow hkm hf hsupp lam

/-- Weighted order-`m` (`1 ≤ m`) Helffer–Sjöstrand identity on `ℝ × ℝ`. -/
theorem weighted_helfferSjostrand {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (hsupp : HasCompactSupport f) (lam : ℝ) :
    -(1 / (Real.pi : ℂ)) * ∫ q : ℝ × ℝ,
        dbarWeightedAlmostAnalyticExt m f q.1 q.2 /
          ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ)) ∂(volume.prod volume) =
      f lam := by
  have heq :
      (∫ q : ℝ × ℝ, dbarWeightedAlmostAnalyticExt m f q.1 q.2 /
          ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ)) ∂(volume.prod volume)) =
      ∫ q : ℝ × ℝ, dbarWeightedAlmostAnalyticExt m f q.1 q.2 *
          ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ 1 ∂(volume.prod volume) :=
    integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
      dsimp only
      rw [pow_one, div_eq_mul_inv])
  rw [heq]
  simpa using weighted_helfferSjostrand_pow (k := 0) hm hf hsupp lam

/-- Affine-rescaled weighted iterated-resolvent Helffer–Sjöstrand identity: for `s ≠ 0` and
`k + 1 ≤ m`, `-(1 / π) ∫_{ℝ×ℝ} ∂_z̄ f̃_m^w(x, y) (s(x + iy) + a - λ)^{-(k+1)} =
(k! s^{k+1})⁻¹ f^{(k)}((λ - a) / s)`. -/
theorem weighted_helfferSjostrand_rescaled_pow {m k : ℕ} (hkm : k + 1 ≤ m) {f : ℝ → ℂ}
    (hf : ContDiff ℝ (m + 1) f) (hsupp : HasCompactSupport f) {s : ℝ} (hs : s ≠ 0)
    (a lam : ℝ) :
    -(1 / (Real.pi : ℂ)) * ∫ q : ℝ × ℝ,
        dbarWeightedAlmostAnalyticExt m f q.1 q.2 *
          ((s : ℂ) * ((q.1 : ℂ) + I * (q.2 : ℂ)) + (a : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1)
          ∂(volume.prod volume) =
      ((Nat.factorial k : ℂ)⁻¹ * (s : ℂ)⁻¹ ^ (k + 1)) *
        iteratedDeriv k f ((lam - a) / s) := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hfac : ∀ x y : ℝ,
      ((s : ℂ) * ((x : ℂ) + I * (y : ℂ)) + (a : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1) =
      (s : ℂ)⁻¹ ^ (k + 1) *
        ((x : ℂ) + I * (y : ℂ) - (((lam - a) / s : ℝ) : ℂ))⁻¹ ^ (k + 1) := fun x y ↦ by
    have hlin : (s : ℂ) * ((x : ℂ) + I * (y : ℂ)) + (a : ℂ) - (lam : ℂ) =
        (s : ℂ) * ((x : ℂ) + I * (y : ℂ) - (((lam - a) / s : ℝ) : ℂ)) := by
      push_cast; field_simp [hsC]; ring
    rw [hlin, mul_inv, mul_pow]
  let J : ℂ := ∫ q : ℝ × ℝ, dbarWeightedAlmostAnalyticExt m f q.1 q.2 *
    ((q.1 : ℂ) + I * (q.2 : ℂ) - (((lam - a) / s : ℝ) : ℂ))⁻¹ ^ (k + 1) ∂(volume.prod volume)
  have hint :
      (∫ q : ℝ × ℝ, dbarWeightedAlmostAnalyticExt m f q.1 q.2 *
          ((s : ℂ) * ((q.1 : ℂ) + I * (q.2 : ℂ)) + (a : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1)
          ∂(volume.prod volume)) = (s : ℂ)⁻¹ ^ (k + 1) * J := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
      dsimp only; rw [hfac q.1 q.2]; ring)
  rw [hint]
  have hbase : -(1 / (Real.pi : ℂ)) * J =
      (Nat.factorial k : ℂ)⁻¹ * iteratedDeriv k f ((lam - a) / s) :=
    weighted_helfferSjostrand_pow hkm hf hsupp ((lam - a) / s)
  calc -(1 / (Real.pi : ℂ)) * ((s : ℂ)⁻¹ ^ (k + 1) * J)
      = (s : ℂ)⁻¹ ^ (k + 1) * (-(1 / (Real.pi : ℂ)) * J) := by ring
    _ = (s : ℂ)⁻¹ ^ (k + 1) * ((Nat.factorial k : ℂ)⁻¹ * iteratedDeriv k f ((lam - a) / s)) := by
        rw [hbase]
    _ = _ := by ring

private lemma iteratedDeriv_ofReal (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (f t : ℂ)) x = ((iteratedDeriv k f x : ℝ) : ℂ) := by
  induction k generalizing f x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    let df : ℝ → ℝ := deriv f
    have hderiv : deriv (fun t : ℝ ↦ (f t : ℂ)) = fun t : ℝ ↦ (df t : ℂ) := by
      ext t
      by_cases hf' : DifferentiableAt ℝ f t
      · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf'.hasDerivAt).deriv
      · have hnot : ¬ DifferentiableAt ℝ (fun u : ℝ ↦ (f u : ℂ)) t := by
          intro hC
          have hre : DifferentiableAt ℝ (fun u : ℝ ↦ Complex.re (f u : ℂ)) t :=
            Complex.reCLM.differentiableAt.comp t hC
          exact hf' (by simpa using hre)
        dsimp only [df]
        rw [deriv_zero_of_not_differentiableAt hf', deriv_zero_of_not_differentiableAt hnot,
          Complex.ofReal_zero]
    rw [hderiv, ih df x]

/-- Real-valued affine-rescaled weighted iterated-resolvent Helffer–Sjöstrand identity for
`f ∈ C_c^{m+1}(ℝ, ℝ)`. -/
theorem weighted_helfferSjostrand_ofReal_rescaled_pow {m k : ℕ} (hkm : k + 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + 1) f) (hsupp : HasCompactSupport f) {s : ℝ} (hs : s ≠ 0)
    (a lam : ℝ) :
    -(1 / (Real.pi : ℂ)) * ∫ q : ℝ × ℝ,
        dbarWeightedAlmostAnalyticExt m (fun t : ℝ ↦ (f t : ℂ)) q.1 q.2 *
          ((s : ℂ) * ((q.1 : ℂ) + I * (q.2 : ℂ)) + (a : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1)
          ∂(volume.prod volume) =
      ((Nat.factorial k : ℂ)⁻¹ * (s : ℂ)⁻¹ ^ (k + 1)) *
        ((iteratedDeriv k f ((lam - a) / s) : ℝ) : ℂ) := by
  rw [← iteratedDeriv_ofReal k f ((lam - a) / s)]
  exact weighted_helfferSjostrand_rescaled_pow hkm (Complex.ofRealCLM.contDiff.comp hf)
    (hsupp.comp_left Complex.ofReal_zero) hs a lam

end WeightedHelfferSjostrand

section CutoffApproximation

private lemma iteratedDeriv_eq_zero_of_notMem_tsupport_real {φ : ℝ → ℝ} {x : ℝ}
    (hx : x ∉ tsupport φ) (j : ℕ) : iteratedDeriv j φ x = 0 := by
  rw [((notMem_tsupport_iff_eventuallyEq.mp hx).iteratedDeriv j).eq_of_nhds]; simp

private lemma iteratedDeriv_const_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : ℕ} (hl : l ≠ 0) (c : E) (x : ℝ) :
    iteratedDeriv l (fun _ : ℝ ↦ c) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
  rw [iteratedDeriv_succ', deriv_const']
  clear c hl
  induction m generalizing x with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ', deriv_const']; exact ih x

private lemma contDiff_cutoff_mul {n : WithTop ℕ∞} (hn : n ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    {f : ℝ → ℂ} (hf : ContDiff ℝ n f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (R : ℝ) :
    ContDiff ℝ n (fun x : ℝ ↦ f x * (φ (x / R) : ℂ)) :=
  hf.mul (Complex.ofRealCLM.contDiff.comp ((hφ.of_le hn).comp (contDiff_id.div_const R)))

/-- The standard smooth cutoff `hsCutoff` has compact support contained in `[-2, 2]`. -/
theorem hasCompactSupport_hsCutoff : HasCompactSupport hsCutoff :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    fun _ hx ↦ by_contra fun hnot ↦
      hx (hsCutoff_eq_zero_of_two_le_abs (not_le.mp fun h ↦ hnot (abs_le.mp h)).le)

/-- Any continuous bounded function `f : ℝ → ℂ` satisfies `⟨x⟩^{-2} ‖f x‖ ∈ L^1(ℝ)`. -/
theorem integrable_japScalar_zpow_neg_two_mul_of_bounded {f : ℝ → ℂ} (hf_cont : Continuous f)
    {C₀ : ℝ} (hf_bdd : ∀ x : ℝ, ‖f x‖ ≤ C₀) :
    Integrable (fun x : ℝ ↦ japScalar x ^ (-2 : ℤ) * ‖f x‖) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ japScalar x ^ (-2 : ℤ) * ‖f x‖) volume :=
    ((continuous_japScalar.zpow₀ _ fun x ↦ Or.inl (japScalar_ne_zero x)).mul
      hf_cont.norm).aestronglyMeasurable
  refine (integrable_inv_one_add_sq.const_mul C₀).mono' hmeas
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hj2 : japScalar x ^ (-2 : ℤ) = (1 + x ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_two, ← sq, japScalar_sq]
  rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg (japScalar_pos x).le _) (norm_nonneg _)), hj2]
  exact (mul_le_mul_of_nonneg_left (hf_bdd x) (by positivity)).trans_eq (mul_comm _ _)

/-- Boundedness of `iteratedDeriv k f` for `1 ≤ k ≤ n + 1` deduced from `C^{n+2}` regularity
and Japanese-bracket integrability of `k + 1`. -/
theorem exists_bound_iteratedDeriv_of_integrable_japScalar {n : ℕ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ (n + 2) f)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦ japScalar x ^ ((k : ℤ) - 2) * ‖iteratedDeriv k f x‖))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖iteratedDeriv k f x‖ ≤ C := by
  have hcont_succ := hf.continuous_iteratedDeriv (k + 1)
    (Nat.cast_le.mpr (by omega : k + 1 ≤ n + 2))
  have hint_succ : Integrable (iteratedDeriv (k + 1) f) := by
    refine (hf_int (k + 1) (Finset.mem_range.mpr (by omega))).mono'
      hcont_succ.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    have h1 : 1 ≤ japScalar x ^ (((k + 1 : ℕ) : ℤ) - 2) :=
      one_le_zpow₀ (one_le_japScalar x) (by omega)
    simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (iteratedDeriv (k + 1) f x))
  refine ⟨‖iteratedDeriv k f 0‖ + ∫ t : ℝ, ‖iteratedDeriv (k + 1) f t‖,
    add_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _), fun x ↦ ?_⟩
  have hdiff : ∀ t : ℝ, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := fun t ↦ by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv k
      (by exact_mod_cast (by omega : k < n + 2)) t).hasDerivAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdiff t)
    (hcont_succ.intervalIntegrable 0 x)
  have hsplit : iteratedDeriv k f x =
      iteratedDeriv k f 0 + ∫ t in (0 : ℝ)..x, iteratedDeriv (k + 1) f t := by rw [hftc]; ring
  have hint_norm : ‖∫ t in (0 : ℝ)..x, iteratedDeriv (k + 1) f t‖ ≤
      ∫ t : ℝ, ‖iteratedDeriv (k + 1) f t‖ := by
    rcases le_total 0 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hint_succ.norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _))
    · rw [intervalIntegral.integral_of_ge hx, norm_neg]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hint_succ.norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _))
  calc ‖iteratedDeriv k f x‖
      ≤ ‖iteratedDeriv k f 0‖ + ‖∫ t in (0 : ℝ)..x, iteratedDeriv (k + 1) f t‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl hint_norm

private lemma norm_japScalar_mul_iteratedDeriv_cutoff_sub_le {m p k : ℕ} (hk : k ≤ m + 1)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_nonneg : ∀ x : ℝ, 0 ≤ φ x)
    (hφ_le : ∀ x : ℝ, φ x ≤ 1) {M : ℝ} (hφ_tsupp : ∀ u ∈ tsupport φ, |u| ≤ M)
    {Cφ : ℕ → ℝ} (hCφ_nonneg : ∀ l, 0 ≤ Cφ l) (hCφ : ∀ l u, ‖iteratedDeriv l φ u‖ ≤ Cφ l)
    {R : ℝ} (hR1 : 1 ≤ R) (x : ℝ) :
    japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) *
        ‖iteratedDeriv k (fun t : ℝ ↦ f t * (φ (t / R) : ℂ) - f t) x‖ ≤
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (if j = k then 1 else
            Cφ (k - j) * Real.sqrt (1 + M ^ 2) ^ (k - j))) *
          (japScalar x ^ ((j : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv j f x‖) := by
  have hR0 : R ≠ 0 := by linarith
  let ψ : ℝ → ℂ := fun t ↦ (φ (t / R) : ℂ) - 1
  have hψ_cd : ContDiff ℝ k ψ := (Complex.ofRealCLM.contDiff.comp
    ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_id.div_const R))).sub
    contDiff_const
  rw [show (fun t : ℝ ↦ f t * (φ (t / R) : ℂ) - f t) = f * ψ from funext fun t ↦ by dsimp [ψ]; ring,
    iteratedDeriv_mul ((hf.of_le (Nat.cast_le.mpr hk)).contDiffAt) hψ_cd.contDiffAt]
  have htri : japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) *
      ‖∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℂ) * iteratedDeriv j f x * iteratedDeriv (k - j) ψ x‖ ≤
      ∑ j ∈ Finset.range (k + 1), japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) *
        ((k.choose j : ℝ) * ‖iteratedDeriv j f x‖ * ‖iteratedDeriv (k - j) ψ x‖) := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
      (zpow_nonneg (japScalar_pos x).le _)).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, norm_mul, Complex.norm_natCast]
  refine htri.trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hjk : j = k
  · subst hjk
    simp only [Nat.sub_self, iteratedDeriv_zero, ↓reduceIte, mul_one, ψ]
    have hψ0 : ‖(φ (x / R) : ℂ) - 1‖ ≤ 1 := by
      rw [show (φ (x / R) : ℂ) - 1 = ((φ (x / R) - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hφ_nonneg (x / R), hφ_le (x / R)]
    have h0J : 0 ≤ japScalar x ^ ((j : ℤ) - (p : ℤ) - 1) := zpow_nonneg (japScalar_pos x).le _
    exact (by gcongr : japScalar x ^ ((j : ℤ) - (p : ℤ) - 1) *
      ((j.choose j : ℝ) * ‖iteratedDeriv j f x‖ * ‖(φ (x / R) : ℂ) - 1‖) ≤
      japScalar x ^ ((j : ℤ) - (p : ℤ) - 1) *
        ((j.choose j : ℝ) * ‖iteratedDeriv j f x‖ * 1)).trans_eq (by ring)
  · simp only [hjk, ↓reduceIte]
    set l : ℕ := k - j
    have hψ_deriv : iteratedDeriv l ψ x = ((R⁻¹ ^ l * iteratedDeriv l φ (R⁻¹ * x) : ℝ) : ℂ) := by
      have hφC : ContDiff ℝ l (fun t : ℝ ↦ (φ (R⁻¹ * t) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ((hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (contDiff_const.mul contDiff_id))
      have h1 : iteratedDeriv l (fun _ : ℝ ↦ (1 : ℂ)) x = 0 :=
        iteratedDeriv_const_of_ne_zero (by omega : l ≠ 0) 1 x
      rw [show ψ = (fun t : ℝ ↦ (φ (R⁻¹ * t) : ℂ)) - fun _ : ℝ ↦ (1 : ℂ) from
          funext fun t ↦ by simp [ψ, div_eq_inv_mul],
        iteratedDeriv_sub hφC.contDiffAt contDiffAt_const, h1, sub_zero]
      rw [show (fun t : ℝ ↦ (φ (R⁻¹ * t) : ℂ)) = fun t : ℝ ↦ ((fun u : ℝ ↦ φ (R⁻¹ * u)) t : ℂ) from
          rfl,
        iteratedDeriv_ofReal,
        iteratedDeriv_comp_const_mul (hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)) R⁻¹]
    rw [hψ_deriv, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (inv_pos.mpr (by linarith : 0 < R))]
    by_cases hu : R⁻¹ * x ∈ tsupport φ
    · have hu_abs : |x| ≤ M * R := by
        have huM := hφ_tsupp _ hu
        rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < R))] at huM
        calc |x| = R * (R⁻¹ * |x|) := by field_simp [hR0]
          _ ≤ R * M := mul_le_mul_of_nonneg_left huM (by linarith)
          _ = M * R := mul_comm _ _
      have hRl : R⁻¹ ^ l ≤ Real.sqrt (1 + M ^ 2) ^ l * japScalar x ^ (-(l : ℤ)) := by
        calc R⁻¹ ^ l ≤ (Real.sqrt (1 + M ^ 2) * (japScalar x)⁻¹) ^ l :=
              pow_le_pow_left₀ (by positivity) (inv_le_sqrt_mul_inv_japScalar hR1 hu_abs) l
          _ = Real.sqrt (1 + M ^ 2) ^ l * (japScalar x)⁻¹ ^ l := mul_pow _ _ _
          _ = Real.sqrt (1 + M ^ 2) ^ l * japScalar x ^ (-(l : ℤ)) := by
              rw [inv_pow]; congr 1; rw [← zpow_natCast, ← zpow_neg]
      have hC_φ : |iteratedDeriv l φ (R⁻¹ * x)| ≤ Cφ l := by
        simpa [Real.norm_eq_abs] using hCφ l (R⁻¹ * x)
      have hprod : R⁻¹ ^ l * |iteratedDeriv l φ (R⁻¹ * x)| ≤
          Cφ l * Real.sqrt (1 + M ^ 2) ^ l * japScalar x ^ (-(l : ℤ)) :=
        (mul_le_mul hRl hC_φ (abs_nonneg _) (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
          (zpow_nonneg (japScalar_pos x).le _))).trans_eq (by ring)
      have hzpow : japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * japScalar x ^ (-(l : ℤ)) =
          japScalar x ^ ((j : ℤ) - (p : ℤ) - 1) := by
        rw [← zpow_add₀ (japScalar_ne_zero x)]; congr 1; omega
      have h0J : 0 ≤ japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) := zpow_nonneg (japScalar_pos x).le _
      exact (by gcongr : japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * ((k.choose j : ℝ) *
        ‖iteratedDeriv j f x‖ * (R⁻¹ ^ l * |iteratedDeriv l φ (R⁻¹ * x)|)) ≤
        japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * ((k.choose j : ℝ) * ‖iteratedDeriv j f x‖ *
          (Cφ l * Real.sqrt (1 + M ^ 2) ^ l * japScalar x ^ (-(l : ℤ))))).trans_eq
        (by calc _ = (k.choose j : ℝ) * (Cφ l * Real.sqrt (1 + M ^ 2) ^ l) *
            ((japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * japScalar x ^ (-(l : ℤ))) *
              ‖iteratedDeriv j f x‖) := by ring
          _ = _ := by rw [hzpow])
    · rw [iteratedDeriv_eq_zero_of_notMem_tsupport_real hu l, abs_zero, mul_zero, mul_zero,
        mul_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCφ_nonneg l)
        (pow_nonneg (Real.sqrt_nonneg _) _))) (mul_nonneg (zpow_nonneg (japScalar_pos x).le _)
        (norm_nonneg _))

private lemma exists_tsupport_and_deriv_bounds_of_hasCompactSupport {φ : ℝ → ℝ}
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    ∃ M ≥ 0, (∀ u ∈ tsupport φ, |u| ≤ M) ∧
      ∀ l : ℕ, ∃ C ≥ 0, ∀ u : ℝ, ‖iteratedDeriv l φ u‖ ≤ C := by
  obtain ⟨M₀, hM₀⟩ := hφ_supp.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max M₀ 0, le_max_right _ _, fun u hu ↦
    (by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hM₀ hu : |u| ≤ M₀).trans
      (le_max_left _ _), fun l ↦ ?_⟩
  have hc := hφ_cd.continuous_iteratedDeriv l (WithTop.coe_le_coe.mpr le_top)
  have hs : HasCompactSupport (iteratedDeriv l φ) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp fun u hu ↦
      by_contra fun hu_not ↦ hu (iteratedDeriv_eq_zero_of_notMem_tsupport_real hu_not l)
  obtain ⟨C, hC⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hs.norm
  exact ⟨max C 0, le_max_right _ _, fun u ↦ (hC (Set.mem_range_self u)).trans (le_max_left _ _)⟩

private lemma integrable_japScalar_cutoff_sub_k {m p k : ℕ} (hk : k ≤ m + 1)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (hf_int : ∀ j ∈ Finset.range (m + 2),
      Integrable (fun x : ℝ ↦ japScalar x ^ ((j : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv j f x‖))
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_nonneg : ∀ x : ℝ, 0 ≤ φ x)
    (hφ_le : ∀ x : ℝ, φ x ≤ 1) {M : ℝ} (hφ_tsupp : ∀ u ∈ tsupport φ, |u| ≤ M)
    {Cφ : ℕ → ℝ} (hCφ_nonneg : ∀ l, 0 ≤ Cφ l) (hCφ : ∀ l u, ‖iteratedDeriv l φ u‖ ≤ Cφ l)
    {R : ℝ} (hR1 : 1 ≤ R) :
    Integrable (fun x : ℝ ↦ japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) *
      ‖iteratedDeriv k (fun t : ℝ ↦ f t * (φ (t / R) : ℂ) - f t) x‖) := by
  have hg_cd : ContDiff ℝ (m + 1) (fun t : ℝ ↦ f t * (φ (t / R) : ℂ) - f t) :=
    (contDiff_cutoff_mul (by norm_cast; exact le_top) hf hφ_cd R).sub hf
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) *
      ‖iteratedDeriv k (fun t : ℝ ↦ f t * (φ (t / R) : ℂ) - f t) x‖) volume :=
    ((continuous_japScalar.zpow₀ _ fun x ↦ Or.inl (japScalar_ne_zero x)).mul
      (hg_cd.continuous_iteratedDeriv k (Nat.cast_le.mpr hk)).norm).aestronglyMeasurable
  have hbound_int : Integrable (fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℝ) * (if j = k then 1 else Cφ (k - j) * Real.sqrt (1 + M ^ 2) ^ (k - j))) *
        (japScalar x ^ ((j : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv j f x‖)) volume :=
    integrable_finsetSum _ fun j hj ↦ by
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (hf_int j (Finset.mem_range.mpr (by omega))).const_mul _
  refine hbound_int.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg (japScalar_pos x).le _) (norm_nonneg _))]
  exact norm_japScalar_mul_iteratedDeriv_cutoff_sub_le hk hf hφ_cd hφ_nonneg hφ_le hφ_tsupp
    hCφ_nonneg hCφ hR1 x

private lemma tendsto_integral_japScalar_cutoff_sub_k {m p k : ℕ} (hk : k ≤ m + 1)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (hf_int : ∀ j ∈ Finset.range (m + 2),
      Integrable (fun x : ℝ ↦ japScalar x ^ ((j : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv j f x‖))
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_one : ∀ x ∈ Set.Icc (-1 : ℝ) 1, φ x = 1)
    (hφ_nonneg : ∀ x : ℝ, 0 ≤ φ x) (hφ_le : ∀ x : ℝ, φ x ≤ 1) :
    Tendsto (fun R : ℝ ↦ ∫ x : ℝ, japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) *
      ‖iteratedDeriv k (fun t : ℝ ↦ f t * (φ (t / R) : ℂ) - f t) x‖) atTop (𝓝 0) := by
  obtain ⟨M, _, hφ_tsupp, hB_φ⟩ :=
    exists_tsupport_and_deriv_bounds_of_hasCompactSupport hφ_cd hφ_supp
  choose Cφ hCφ_nonneg hCφ using hB_φ
  let g : ℝ → ℝ → ℂ := fun R t ↦ f t * (φ (t / R) : ℂ) - f t
  let bound : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (k + 1),
    ((k.choose j : ℝ) * (if j = k then 1 else Cφ (k - j) * Real.sqrt (1 + M ^ 2) ^ (k - j))) *
      (japScalar x ^ ((j : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv j f x‖)
  have hbound_int : Integrable bound volume := integrable_finsetSum _ fun j hj ↦ by
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (hf_int j (Finset.mem_range.mpr (by omega))).const_mul _
  have hF_meas : ∀ᶠ R in (atTop : Filter ℝ), AEStronglyMeasurable (fun x : ℝ ↦
      japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv k (g R) x‖) volume := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    exact (integrable_japScalar_cutoff_sub_k hk hf hf_int hφ_cd hφ_nonneg hφ_le hφ_tsupp
      hCφ_nonneg hCφ hR1).aestronglyMeasurable
  have hF_bound : ∀ᶠ R in (atTop : Filter ℝ), ∀ᵐ x : ℝ ∂volume,
      ‖japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv k (g R) x‖‖ ≤ bound x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg (japScalar_pos x).le _) (norm_nonneg _))]
    exact norm_japScalar_mul_iteratedDeriv_cutoff_sub_le hk hf hφ_cd hφ_nonneg hφ_le hφ_tsupp
      hCφ_nonneg hCφ hR1 x
  have hF_lim : ∀ᵐ x : ℝ ∂volume, Tendsto (fun R : ℝ ↦
      japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv k (g R) x‖) atTop (𝓝 (0 : ℝ)) := by
    refine Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max |x| 0)] with R hR
    have hR_pos : 0 < R := lt_of_le_of_lt (le_max_right _ _) hR
    have hev : g R =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_abs continuous_const).mem_nhds
        (lt_of_le_of_lt (le_max_left _ _) hR)) fun t ht ↦ by
      have ht_le : |t / R| ≤ 1 := by
        rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]; exact ht.le
      simp [g, hφ_one (t / R) (abs_le.mp ht_le)]
    simp [hev.iteratedDeriv_eq k]
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int hF_lim

/-- General cutoff-approximation stability for `p + 1 ≤ m` under Japanese-bracket integrability
of order `(k : ℤ) - (p : ℤ) - 1`. -/
theorem tendsto_integral_norm_dbarWeightedAlmostAnalyticExt_cutoff_sub_general {m p : ℕ}
    (hpm : p + 1 ≤ m) {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (hf_int : ∀ k ∈ Finset.range (m + 2),
      Integrable (fun x : ℝ ↦ japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) * ‖iteratedDeriv k f x‖))
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_one : ∀ x ∈ Set.Icc (-1 : ℝ) 1, φ x = 1)
    (hφ_nonneg : ∀ x : ℝ, 0 ≤ φ x) (hφ_le : ∀ x : ℝ, φ x ≤ 1) :
    Tendsto (fun R : ℝ ↦ ∫ q : ℝ × ℝ,
        ‖dbarWeightedAlmostAnalyticExt m (fun x : ℝ ↦ f x * (φ (x / R) : ℂ) - f x) q.1 q.2‖ *
          |q.2|⁻¹ ^ (p + 1) ∂(volume.prod volume))
      atTop (𝓝 0) := by
  obtain ⟨M, _, hφ_tsupp, hB_φ⟩ :=
    exists_tsupport_and_deriv_bounds_of_hasCompactSupport hφ_cd hφ_supp
  choose Cφ hCφ_nonneg hCφ using hB_φ
  have hsum_tend : Tendsto (fun R : ℝ ↦
      dbarWeightedBoundConst m p * ∑ k ∈ Finset.range (m + 2), ∫ x : ℝ,
        japScalar x ^ ((k : ℤ) - (p : ℤ) - 1) *
          ‖iteratedDeriv k (fun t : ℝ ↦ f t * (φ (t / R) : ℂ) - f t) x‖)
      atTop (𝓝 0) := by
    have hzero : dbarWeightedBoundConst m p * ∑ _k ∈ Finset.range (m + 2), (0 : ℝ) = 0 := by simp
    rw [← hzero]
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun k hk ↦
      tendsto_integral_japScalar_cutoff_sub_k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        hf hf_int hφ_cd hφ_supp hφ_one hφ_nonneg hφ_le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Filter.Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
  have hg_cd : ContDiff ℝ (m + 1) (fun t : ℝ ↦ f t * (φ (t / R) : ℂ) - f t) :=
    (contDiff_cutoff_mul (by norm_cast; exact le_top) hf hφ_cd R).sub hf
  exact integral_norm_dbarWeightedAlmostAnalyticExt_mul_inv_pow_le hpm hg_cd fun k hk ↦
    integrable_japScalar_cutoff_sub_k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      hf hf_int hφ_cd hφ_nonneg hφ_le hφ_tsupp hCφ_nonneg hCφ hR1

/-- Cutoff-approximation stability for `n ≥ 1` (`m = n + 1`, `p = n`) under Japanese-bracket
integrability of weight `⟨x⟩^{k-2}`. -/
theorem tendsto_integral_norm_dbarWeightedAlmostAnalyticExt_cutoff_sub {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (n + 2) f)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦ japScalar x ^ ((k : ℤ) - 2) * ‖iteratedDeriv k f x‖))
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hφ_one : ∀ x ∈ Set.Icc (-1 : ℝ) 1, φ x = 1)
    (hφ_nonneg : ∀ x : ℝ, 0 ≤ φ x) (hφ_le : ∀ x : ℝ, φ x ≤ 1) :
    Tendsto (fun R : ℝ ↦ ∫ q : ℝ × ℝ,
        ‖dbarWeightedAlmostAnalyticExt (n + 1)
            (fun x : ℝ ↦ f x * (φ (x / R) : ℂ) - f x) q.1 q.2‖ *
          |q.2|⁻¹ ^ (n + 1) ∂(volume.prod volume))
      atTop (𝓝 0) :=
  tendsto_integral_norm_dbarWeightedAlmostAnalyticExt_cutoff_sub_general (m := n + 1) (p := n)
    le_rfl hf (integrable_japScalar_sub_sub_one_of_one_le hn hf hf_int) hφ_cd hφ_supp hφ_one
    hφ_nonneg hφ_le

/-- Specialization of `tendsto_integral_norm_dbarWeightedAlmostAnalyticExt_cutoff_sub` to the
standard smooth cutoff `hsCutoff`. -/
theorem tendsto_integral_norm_dbarWeightedAlmostAnalyticExt_hsCutoff_sub {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (n + 2) f)
    (hf_int : ∀ k ∈ Finset.range (n + 3),
      Integrable (fun x : ℝ ↦ japScalar x ^ ((k : ℤ) - 2) * ‖iteratedDeriv k f x‖)) :
    Tendsto (fun R : ℝ ↦ ∫ q : ℝ × ℝ,
        ‖dbarWeightedAlmostAnalyticExt (n + 1)
            (fun x : ℝ ↦ f x * (hsCutoff (x / R) : ℂ) - f x) q.1 q.2‖ *
          |q.2|⁻¹ ^ (n + 1) ∂(volume.prod volume))
      atTop (𝓝 0) :=
  tendsto_integral_norm_dbarWeightedAlmostAnalyticExt_cutoff_sub hn hf hf_int
    hsCutoff_contDiff hasCompactSupport_hsCutoff
    (fun _ hx ↦ hsCutoff_eq_one_of_abs_le_one (abs_le.mpr hx))
    hsCutoff_nonneg hsCutoff_le_one

/-- Uniform supremum bound in `R ≥ 1` and `x ∈ ℝ` on `iteratedDeriv k (t ↦ f t * hsCutoff (t / R))`
for a `C^k` real function `f` with bounded derivatives up to order `k`. -/
theorem exists_uniform_bound_iteratedDeriv_hsCutoff_mul_real {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ k f)
    (hf_bdd : ∀ j ≤ k, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |iteratedDeriv j f x| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃R : ℝ⦄, 1 ≤ R → ∀ x : ℝ,
        |iteratedDeriv k (fun t : ℝ ↦ f t * hsCutoff (t / R)) x| ≤ C := by
  obtain ⟨_, _, _, hB_φ⟩ :=
    exists_tsupport_and_deriv_bounds_of_hasCompactSupport hsCutoff_contDiff
      hasCompactSupport_hsCutoff
  choose Cφ hCφ_nonneg hCφ using hB_φ
  let Bf : ℕ → ℝ := fun j ↦ if hj : j ≤ k then Classical.choose (hf_bdd j hj) else 0
  have hBf_nn : ∀ j ≤ k, 0 ≤ Bf j := fun j hj ↦ by
    simpa [Bf, hj] using (Classical.choose_spec (hf_bdd j hj)).1
  have hBf_le : ∀ j ≤ k, ∀ x : ℝ, |iteratedDeriv j f x| ≤ Bf j := fun j hj x ↦ by
    simpa [Bf, hj] using (Classical.choose_spec (hf_bdd j hj)).2 x
  refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Bf j * Cφ (k - j),
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (hBf_nn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) (hCφ_nonneg _),
    fun R hR1 x ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ hsCutoff (R⁻¹ * t)
  have hg_cd : ContDiff ℝ k g :=
    (hsCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_const.mul contDiff_id)
  rw [show (fun t : ℝ ↦ f t * hsCutoff (t / R)) = f * g from
      funext fun t ↦ by simp [g, div_eq_inv_mul],
    iteratedDeriv_mul hf.contDiffAt hg_cd.contDiffAt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hg_deriv : iteratedDeriv (k - j) g x = R⁻¹ ^ (k - j) *
      iteratedDeriv (k - j) hsCutoff (R⁻¹ * x) :=
    congrFun (iteratedDeriv_comp_const_mul
      (hsCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)) R⁻¹) x
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hg_deriv,
    abs_mul, abs_pow, abs_of_pos (inv_pos.mpr (by linarith : 0 < R))]
  have hRpow : R⁻¹ ^ (k - j) ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR1)
  have hCφ_j : |iteratedDeriv (k - j) hsCutoff (R⁻¹ * x)| ≤ Cφ (k - j) := by
    simpa [Real.norm_eq_abs] using hCφ (k - j) (R⁻¹ * x)
  have hg_le : R⁻¹ ^ (k - j) * |iteratedDeriv (k - j) hsCutoff (R⁻¹ * x)| ≤ Cφ (k - j) :=
    (mul_le_mul hRpow hCφ_j (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hBf_le j hj_le x) (Nat.cast_nonneg _)) hg_le
    (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hBf_nn j hj_le))

/-- Pointwise convergence as `R → ∞` of `iteratedDeriv k (t ↦ f t * hsCutoff (t / R)) x` to
`iteratedDeriv k f x`. -/
theorem tendsto_iteratedDeriv_hsCutoff_mul_real (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    Tendsto (fun R : ℝ ↦ iteratedDeriv k (fun t : ℝ ↦ f t * hsCutoff (t / R)) x)
      atTop (𝓝 (iteratedDeriv k f x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (max |x| 0)] with R hR
  have hR_pos : 0 < R := lt_of_le_of_lt (le_max_right _ _) hR
  have hev : (fun t : ℝ ↦ f t * hsCutoff (t / R)) =ᶠ[𝓝 x] f :=
    Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_abs continuous_const).mem_nhds
        (lt_of_le_of_lt (le_max_left _ _) hR)) fun t ht ↦ by
      have ht_le : |t / R| ≤ 1 := by
        rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]; exact ht.le
      simp [hsCutoff_eq_one_of_abs_le_one ht_le]
  exact hev.iteratedDeriv_eq k |>.symm

end CutoffApproximation

end HelfferSjostrand
