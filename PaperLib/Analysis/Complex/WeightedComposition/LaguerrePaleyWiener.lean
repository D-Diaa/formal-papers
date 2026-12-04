/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import PaperLib.Analysis.Complex.WeightedComposition.CompactDifference

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.Lp.Multiplication
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Laguerre–Cayley Unitary Equivalence and Essential Spectrum of Parabolic Linear-Fractional Models

This module constructs the unitary Laguerre–Cayley transform
`PaperLib.HardySpace.laguerreCayleyEquiv` from `L²(gammaMeasure 1 1)` onto the boundary Hardy
Hilbert space `TauCeti.HardySpace` (`H²`) sending the `n`-th orthonormal Laguerre polynomial to
`(-1)^n • hardyBasis n`, establishes its holomorphic disk-function Laplace representation on
`Metric.ball (0 : ℂ) 1`, intertwines the weighted parabolic linear-fractional composition operator
`W_{2 / ((s + 2) - s z), parabolicLinFrac s}` (`0 < s.re`) with bounded exponential multiplication
`PaperLib.MeasureTheory.Lp.parabolicGammaMulOp` on `L²(gammaMeasure 1 1)`, and combines this
unitary conjugation with Bourdon's Compact Difference Theorem to determine the exact Fredholm
essential spectrum of `C_{parabolicLinFrac s}`:
`essentialSpectrum ℂ C_{parabolicLinFrac s} = {e^{-s t} : t ≥ 0} ∪ {0}`.

## Main definitions

* `PaperLib.Complex.parabolicModelWeight`: canonical bounded holomorphic prefactor
  `2 / ((s + 2) - s z)` (`q_s 1 = 1`) on `ball 0 1`.
* `PaperLib.MeasureTheory.Lp.parabolicGammaMulOp`: bounded multiplication operator
  `x ↦ exp (-(s / 2) * x)` on `Lp ℂ 2 (gammaMeasure 1 1)` for `0 < s.re`.
* `PaperLib.HardySpace.laguerreCayleyEquiv`: unitary equivalence
  `Lp ℂ 2 (gammaMeasure 1 1) ≃ₗᵢ[ℂ] HardySpace` mapping the `n`-th Laguerre basis vector to
  `(-1)^n • hardyBasis n`.

## Main results

* `PaperLib.Complex.parabolicModelWeight_def`, `PaperLib.Complex.parabolicModelWeight_one`,
  `PaperLib.Complex.isBoundedHolomorphicOn_parabolicModelWeight`: definitional formula, value `1`
  at `1`, and bounded holomorphicity on `ball 0 1`.
* `PaperLib.MeasureTheory.Lp.parabolicGammaMulOp_ae`,
  `PaperLib.MeasureTheory.Lp.essentialSpectrum_parabolicGammaMulOp`: almost-everywhere action and
  exact Fredholm essential spectrum `{e^{-s t} : t ≥ 0} ∪ {0}` for `0 < s.re`.
* `PaperLib.HardySpace.laguerreCayleyEquiv_laguerreHilbertBasis`,
  `PaperLib.HardySpace.diskFunction_laguerreCayleyEquiv`: basis action and Laplace integral
  representation `(1 - z)⁻¹ * ∫ x, exp (-(z / (1 - z)) * x) * g x ∂(gammaMeasure 1 1)` on
  `ball 0 1`.
* `PaperLib.HardySpace.weightedCompositionOp_parabolicModelWeight_laguerreCayleyEquiv`,
  `PaperLib.HardySpace.essentialSpectrum_compositionOp_parabolicLinFrac`: unitary conjugation of
  `W_{q_s, parabolicLinFrac s}` to `parabolicGammaMulOp` and exact Fredholm essential spectrum
  `{w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0}` for `0 < s.re`.

## References

* C. C. Cowen, *Linear fractional composition operators on H2*, Integral Equations and Operator
  Theory (1988), `doi:10.1007/bf01272115`.
* P. S. Bourdon and J. H. Shapiro, *Cyclic phenomena for composition operators*, Memoirs of the
  American Mathematical Society (1997), `doi:10.1090/memo/0596`.
* J. H. Shapiro, *Composition Operators and Classical Function Theory*, Springer, 1993,
  `doi:10.1007/978-1-4612-0887-7`.
* A. Böttcher and B. Silbermann, *Analysis of Toeplitz Operators*, Springer, 1990,
  `doi:10.1007/978-3-662-02652-6`.
* M. Rosenblum and J. Rovnyak, *Topics in Hardy Classes and Univalent Functions*, Birkhäuser,
  1994, `doi:10.1007/978-3-0348-8520-1`.
-/

public section

noncomputable section

open _root_.Complex Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Parabolic Normalizing Weight on the Open Unit Disk -/

namespace PaperLib.Complex

open _root_.Complex

/-- Canonical bounded holomorphic rational prefactor `q_s z = 2 / ((s + 2) - s * z)` normalizing the
Cayley–Laplace weight under `PaperLib.Complex.parabolicLinFrac s` (`q_s 1 = 1`). -/
def parabolicModelWeight (s z : ℂ) : ℂ :=
  (2 : ℂ) / ((s + 2) - s * z)

/-- Definitional expansion of `PaperLib.Complex.parabolicModelWeight`. -/
theorem parabolicModelWeight_def (s z : ℂ) :
    parabolicModelWeight s z = (2 : ℂ) / ((s + 2) - s * z) :=
  (rfl)

/-- `PaperLib.Complex.parabolicModelWeight s` takes the value `1` at the boundary fixed point
`1`. -/
@[simp]
theorem parabolicModelWeight_one (s : ℂ) : parabolicModelWeight s 1 = 1 := by
  rw [parabolicModelWeight_def, show (s + 2) - s * 1 = (2 : ℂ) by ring]
  norm_num

private lemma norm_parabolicLinFrac_denom_ge {s z : ℂ} (hs : 0 < s.re)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖s + 2‖ - ‖s‖ ≤ ‖(s + 2) - s * z‖ ∧ 0 < ‖s + 2‖ - ‖s‖ := by
  have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hlt : ‖s‖ < ‖s + 2‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
    simp only [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, _root_.Complex.add_re,
      _root_.Complex.add_im]
    norm_num
    linarith)
  have htri : ‖s + 2‖ - ‖s * z‖ ≤ ‖(s + 2) - s * z‖ := norm_sub_norm_le (s + 2) (s * z)
  have hsz : ‖s * z‖ ≤ ‖s‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg s) hz_le
  exact ⟨by linarith, sub_pos.mpr hlt⟩

/-- For `0 < s.re`, `PaperLib.Complex.parabolicModelWeight s` is bounded and holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem isBoundedHolomorphicOn_parabolicModelWeight {s : ℂ} (hs : 0 < s.re) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (parabolicModelWeight s) := by
  rw [isBoundedHolomorphicOn_iff]
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, (s + 2) - s * z ≠ 0 := fun z hz h0 ↦ by
    obtain ⟨h1, h2⟩ := norm_parabolicLinFrac_denom_ge hs (ball_subset_closedBall hz)
    rw [h0, norm_zero] at h1
    linarith
  have hdiff : DifferentiableOn ℂ (parabolicModelWeight s) (ball (0 : ℂ) 1) :=
    (differentiableOn_const (2 : ℂ)).div
      ((differentiableOn_const (s + 2)).sub ((differentiableOn_const s).mul differentiableOn_id))
      hden_ne
  obtain ⟨_, hgap⟩ := norm_parabolicLinFrac_denom_ge hs (mem_closedBall_self one_pos.le)
  refine ⟨hdiff, 2 / (‖s + 2‖ - ‖s‖), div_nonneg zero_le_two hgap.le, fun z hz ↦ ?_⟩
  rw [parabolicModelWeight_def, norm_div, _root_.Complex.norm_ofNat]
  exact div_le_div_of_nonneg_left zero_le_two hgap
    (norm_parabolicLinFrac_denom_ge hs (ball_subset_closedBall hz)).1

end PaperLib.Complex

/-! ### 2. Exponential Multiplication Operator on `Lp ℂ 2 (gammaMeasure 1 1)` -/

namespace PaperLib.MeasureTheory.Lp

open _root_.Complex _root_.MeasureTheory _root_.MeasureTheory.Lp _root_.ProbabilityTheory

private lemma mem_essentialSpectrum_of_orthonormal_tendsto_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) {μ : ℂ} {u : ℕ → H} (hu : Orthonormal ℂ u)
    (hlim : Tendsto (fun k : ℕ ↦ ‖(T - μ • (1 : H →L[ℂ] H)) (u k)‖) atTop (𝓝 0)) :
    μ ∈ T.essentialSpectrum ℂ := by
  by_contra hnot
  have hfred : (T - μ • (1 : H →L[ℂ] H)).IsFredholm :=
    not_not.mp (ContinuousLinearMap.mem_essentialSpectrum_iff.not.mp hnot)
  obtain ⟨v, hv⟩ := ContinuousLinearMap.isUnit_calkinMk_iff_isFredholm.mpr hfred
  obtain ⟨S, hS⟩ :=
    ContinuousLinearMap.calkinMk_surjective (v.inv : ContinuousLinearMap.CalkinAlgebra ℂ H)
  have hmul : ContinuousLinearMap.calkinMk ℂ H S *
      ContinuousLinearMap.calkinMk ℂ H (T - μ • (1 : H →L[ℂ] H)) = 1 := by
    rw [hS, ← hv]
    exact v.inv_val
  have hK : IsCompactOperator (S.comp (T - μ • (1 : H →L[ℂ] H)) - 1 : H →L[ℂ] H) :=
    ContinuousLinearMap.calkinMk_mul_eq_one_iff.mp hmul
  set K : H →L[ℂ] H := S.comp (T - μ • (1 : H →L[ℂ] H)) - 1
  have hK_lin : IsCompactOperator K.toLinearMap := hK
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ :=
    (hK_lin.isCompact_closure_image_closedBall (𝕜₁ := ℂ) 1).tendsto_subseq fun k ↦
      subset_closure ⟨u k, mem_closedBall_zero_iff.mpr (hu.1 k).le, rfl⟩
  have hST_lim : Tendsto (fun m : ℕ ↦ S ((T - μ • (1 : H →L[ℂ] H)) (u (φ m)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ S.le_opNorm _) ?_
    simpa only [mul_zero, Function.comp_def] using (hlim.comp hφ_mono.tendsto_atTop).const_mul ‖S‖
  have hu_lim : Tendsto (fun m : ℕ ↦ u (φ m)) atTop (𝓝 (0 - y)) := by
    refine (hST_lim.sub hφ_lim).congr fun m ↦ ?_
    simp [K, sub_apply]
  have hdiff_zero : Tendsto (fun m : ℕ ↦ ‖u (φ (m + 1)) - u (φ m)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (((hu_lim.comp (tendsto_add_atTop_nat 1)).sub hu_lim).norm).pow 2
  have hdiff_two : ∀ m : ℕ, ‖u (φ (m + 1)) - u (φ m)‖ ^ 2 = 2 := fun m ↦ by
    have hne : φ (m + 1) ≠ φ m := (hφ_mono (Nat.lt_succ_self m)).ne'
    have horth : ⟪u (φ (m + 1)), u (φ m)⟫_ℂ = 0 :=
      (orthonormal_iff_ite.mp hu _ _).trans (ite_eq_right hne)
    rw [norm_sub_sq (𝕜 := ℂ), hu.1 (φ (m + 1)), hu.1 (φ m), horth]
    norm_num
  have h02 : (2 : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun m ↦ (hdiff_two m).symm) hdiff_zero
  norm_num at h02

private lemma isCompact_parabolicSpiral {s : ℂ} (hs : 0 < s.re) :
    IsCompact ({w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0}) := by
  let f : ℝ → ℂ := fun u ↦ if u ≤ 0 then 0 else Complex.exp (-s * ((-Real.log u : ℝ) : ℂ))
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := by
    intro u hu
    rcases lt_or_eq_of_le hu.1 with hu_pos | rfl
    · have hne : Ioi (0 : ℝ) ∈ 𝓝 u := Ioi_mem_nhds hu_pos
      have hc : ContinuousAt (fun v : ℝ ↦ Complex.exp (-s * ((-Real.log v : ℝ) : ℂ))) u :=
        Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul
            (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu_pos.ne').neg))
      exact (hc.congr (Filter.eventuallyEq_of_mem hne fun v hv ↦
        (ite_eq_right (not_le.mpr hv)).symm)).continuousWithinAt
    · rw [ContinuousWithinAt, show f 0 = 0 by simp [f], tendsto_zero_iff_norm_tendsto_zero,
        Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hε_pos : 0 < min ε 1 := lt_min hε one_pos
      set δ : ℝ := Real.exp (Real.log (min ε 1) / s.re)
      refine ⟨δ, Real.exp_pos _, fun v hv hdist ↦ ?_⟩
      rw [Real.dist_0_eq_abs, abs_of_nonneg hv.1] at hdist
      rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
      rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
      · simp [f, hε]
      · simp only [f, ite_eq_right (not_le.mpr hv_pos), Complex.norm_exp]
        have hre : (-s * ((-Real.log v : ℝ) : ℂ)).re = s.re * Real.log v := by
          simp [Complex.mul_re]
        rw [hre]
        have hlog_lt : Real.log v < Real.log (min ε 1) / s.re := by
          have h1 := (Real.log_lt_log_iff hv_pos (Real.exp_pos _)).mpr hdist
          rwa [Real.log_exp] at h1
        have hmul_lt : s.re * Real.log v < Real.log (min ε 1) := by
          rwa [lt_div_iff₀' hs] at hlog_lt
        exact ((Real.exp_lt_exp.mpr hmul_lt).trans_eq (Real.exp_log hε_pos)).trans_le
          (min_le_left _ _)
  have himg : f '' Icc (0 : ℝ) 1 =
      {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0} := by
    ext w
    simp only [mem_image, mem_Icc, mem_union, Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      rcases eq_or_lt_of_le hu0 with rfl | hu_pos
      · exact Or.inr (by simp [f])
      · refine Or.inl ⟨-Real.log u, neg_nonneg.mpr (Real.log_nonpos hu_pos.le hu1), ?_⟩
        simp [f, not_le.mpr hu_pos]
    · rintro (⟨t, ht, rfl⟩ | rfl)
      · refine ⟨Real.exp (-t), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩, ?_⟩
        simp [f, not_le.mpr (Real.exp_pos (-t)), Real.log_exp]
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [f]⟩
  rw [← himg]
  exact isCompact_Icc.image_of_continuousOn hf_cont

private def gammaExpSymbol (s : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(s / 2) * ((max x 0 : ℝ) : ℂ))

private lemma continuous_gammaExpSymbol (s : ℂ) : Continuous (gammaExpSymbol s) := by
  unfold gammaExpSymbol
  fun_prop

private lemma norm_gammaExpSymbol_le_one {s : ℂ} (hs : 0 < s.re) (x : ℝ) :
    ‖gammaExpSymbol s x‖ ≤ 1 := by
  rw [gammaExpSymbol, Complex.norm_exp, Real.exp_le_one_iff]
  have hre : (-(s / 2) * ((max x 0 : ℝ) : ℂ)).re = -(s.re / 2) * max x 0 := by
    simp [Complex.mul_re]
  rw [hre]
  have hmax : 0 ≤ max x 0 := le_max_right x 0
  nlinarith

private lemma gammaExpSymbol_mem_spiral (s : ℂ) (x : ℝ) :
    gammaExpSymbol s x ∈ {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0} := by
  left
  refine ⟨max x 0 / 2, div_nonneg (le_max_right x 0) two_pos.le, ?_⟩
  rw [gammaExpSymbol]
  congr 1
  push_cast
  ring

private def gammaExpLpInfty {s : ℂ} (hs : 0 < s.re) : Lp ℂ ∞ (gammaMeasure 1 1) :=
  (memLp_top_of_bound (continuous_gammaExpSymbol s).aestronglyMeasurable 1
    (Eventually.of_forall (norm_gammaExpSymbol_le_one hs))).toLp (gammaExpSymbol s)

/-- Bounded multiplication operator on `Lp ℂ 2 (gammaMeasure 1 1)` acting almost everywhere by
`x ↦ Complex.exp (-(s / 2) * (x : ℂ))` for `0 < s.re`. -/
def parabolicGammaMulOp {s : ℂ} (hs : 0 < s.re) :
    Lp ℂ 2 (gammaMeasure 1 1) →L[ℂ] Lp ℂ 2 (gammaMeasure 1 1) :=
  multiplicationOperator (gammaExpLpInfty hs)

/-- Almost-everywhere pointwise action of `PaperLib.MeasureTheory.Lp.parabolicGammaMulOp` under
`gammaMeasure 1 1`. -/
theorem parabolicGammaMulOp_ae {s : ℂ} (hs : 0 < s.re) (g : Lp ℂ 2 (gammaMeasure 1 1)) :
    parabolicGammaMulOp hs g =ᵐ[gammaMeasure 1 1]
      fun x : ℝ ↦ Complex.exp (-(s / 2) * (x : ℂ)) * g x := by
  filter_upwards [multiplicationOperator_ae (gammaExpLpInfty hs) g,
    MemLp.coeFn_toLp (memLp_top_of_bound (continuous_gammaExpSymbol s).aestronglyMeasurable 1
      (Eventually.of_forall (norm_gammaExpSymbol_le_one hs))),
    TauCeti.Probability.ae_pos_gammaMeasure 1 1] with x hmul hsym hx_pos
  rw [parabolicGammaMulOp, hmul, smul_eq_mul, gammaExpLpInfty, hsym, gammaExpSymbol,
    max_eq_left hx_pos.le]

private lemma essentialSpectrum_parabolicGammaMulOp_subset {s : ℂ} (hs : 0 < s.re) :
    (parabolicGammaMulOp hs).essentialSpectrum ℂ ⊆
      {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0} := by
  refine (ContinuousLinearMap.essentialSpectrum_subset_spectrum (parabolicGammaMulOp hs)).trans ?_
  intro μ hμ
  by_contra hnot
  have hclosed : IsClosed ({w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0}) :=
    (isCompact_parabolicSpiral hs).isClosed
  obtain ⟨δ, hδ_pos, hball_disj⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl μ hnot
  have hlow : ∀ x : ℝ, δ ≤ ‖gammaExpSymbol s x - μ‖ := fun x ↦ by
    by_contra! hlt
    have hmem : gammaExpSymbol s x ∈ ball μ δ := by rwa [mem_ball, _root_.dist_eq_norm]
    exact hball_disj hmem (gammaExpSymbol_mem_spiral s x)
  let rFun : ℝ → ℂ := fun x ↦ (μ - gammaExpSymbol s x)⁻¹
  have hr_cont : Continuous rFun :=
    (continuous_const.sub (continuous_gammaExpSymbol s)).inv₀ fun x h0 ↦ by
      rw [Pi.sub_apply] at h0
      have h1 := hlow x
      rw [← neg_sub, _root_.norm_neg, h0, _root_.norm_zero] at h1
      linarith
  have hr_mem : MemLp rFun ∞ (gammaMeasure 1 1) :=
    memLp_top_of_bound hr_cont.aestronglyMeasurable δ⁻¹ <| Eventually.of_forall fun x ↦ by
      rw [norm_inv, inv_le_inv₀ (lt_of_lt_of_le hδ_pos (by rw [_root_.norm_sub_rev]; exact hlow x))
        hδ_pos, _root_.norm_sub_rev]
      exact hlow x
  let rLp : Lp ℂ ∞ (gammaMeasure 1 1) := hr_mem.toLp rFun
  let R : Lp ℂ 2 (gammaMeasure 1 1) →L[ℂ] Lp ℂ 2 (gammaMeasure 1 1) :=
    multiplicationOperator rLp
  set A : Lp ℂ 2 (gammaMeasure 1 1) →L[ℂ] Lp ℂ 2 (gammaMeasure 1 1) :=
    algebraMap ℂ _ μ - parabolicGammaMulOp hs
  have hA_eq : A = multiplicationOperator (algebraMap ℂ _ μ - gammaExpLpInfty hs) := by
    have hsub_lp : algebraMap ℂ (Lp ℂ ∞ (gammaMeasure 1 1)) μ - gammaExpLpInfty hs =
        algebraMap ℂ _ μ + (-1 : ℂ) • gammaExpLpInfty hs := by
      rw [neg_one_smul, ← sub_eq_add_neg]
    rw [hsub_lp, multiplicationOperator_add, multiplicationOperator_smul,
      multiplicationOperator_algebraMap, neg_one_smul, ← sub_eq_add_neg]
    dsimp only [A, parabolicGammaMulOp]
    rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
  have hmul1 : (algebraMap ℂ (Lp ℂ ∞ (gammaMeasure 1 1)) μ - gammaExpLpInfty hs) * rLp = 1 := by
    ext1
    filter_upwards [coeFn_mul (algebraMap ℂ _ μ - gammaExpLpInfty hs) rLp,
      coeFn_sub (algebraMap ℂ _ μ) (gammaExpLpInfty hs),
      coeFn_algebraMap (μ := gammaMeasure 1 1) (R := ℂ) μ,
      MemLp.coeFn_toLp (memLp_top_of_bound (continuous_gammaExpSymbol s).aestronglyMeasurable 1
        (Eventually.of_forall (norm_gammaExpSymbol_le_one hs))),
      hr_mem.coeFn_toLp,
      coeFn_one (E := ℂ) (μ := gammaMeasure 1 1)] with x hm hsub halg hsym hr h1
    rw [hm, Pi.mul_apply, hsub, Pi.sub_apply, halg, Algebra.algebraMap_self_apply,
      gammaExpLpInfty, hsym, hr, h1, Pi.one_apply]
    have hne : μ - gammaExpSymbol s x ≠ 0 := fun h0 ↦ by
      have h := hlow x
      rw [← neg_sub, _root_.norm_neg, h0, _root_.norm_zero] at h
      linarith
    exact mul_inv_cancel₀ hne
  have hmul2 : rLp * (algebraMap ℂ (Lp ℂ ∞ (gammaMeasure 1 1)) μ - gammaExpLpInfty hs) = 1 := by
    rw [mul_comm, hmul1]
  have hmul_one : multiplicationOperator (1 : Lp ℂ ∞ (gammaMeasure 1 1)) =
      (1 : Lp ℂ 2 (gammaMeasure 1 1) →L[ℂ] Lp ℂ 2 (gammaMeasure 1 1)) := by
    rw [← map_one (algebraMap ℂ (Lp ℂ ∞ (gammaMeasure 1 1))),
      multiplicationOperator_algebraMap, one_smul, ContinuousLinearMap.one_def]
  have hAR : A * R = 1 := by
    rw [ContinuousLinearMap.mul_def, hA_eq, multiplicationOperator_comp_multiplicationOperator,
      hmul1, hmul_one]
  have hRA : R * A = 1 := by
    rw [ContinuousLinearMap.mul_def, hA_eq, multiplicationOperator_comp_multiplicationOperator,
      hmul2, hmul_one]
  exact spectrum.mem_iff.mp hμ ⟨⟨A, R, hAR, hRA⟩, rfl⟩

private lemma gammaMeasure_Ioo_pos_and_lt_top {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < gammaMeasure 1 1 (Ioo a b) ∧ gammaMeasure 1 1 (Ioo a b) < ∞ := by
  have _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  refine ⟨?_, measure_lt_top (gammaMeasure 1 1) (Ioo a b)⟩
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ measurableSet_Ioo]
  have hlow : ∀ x ∈ Ioo a b, ENNReal.ofReal (Real.exp (-b)) ≤
      ENNReal.ofReal (gammaPDFReal 1 1 x) := fun x hx ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg (ha.trans hx.1.le), Real.rpow_one,
      Real.Gamma_one, div_one, one_mul, sub_self, Real.rpow_zero, one_mul, one_mul]
    exact Real.exp_le_exp.mpr (by linarith [hx.2])
  have hle : (∫⁻ _ in Ioo a b, ENNReal.ofReal (Real.exp (-b))) ≤
      ∫⁻ x in Ioo a b, ENNReal.ofReal (gammaPDFReal 1 1 x) :=
    setLIntegral_mono' measurableSet_Ioo hlow
  rw [setLIntegral_const, Real.volume_Ioo] at hle
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne') hle

private lemma spiral_subset_essentialSpectrum_parabolicGammaMulOp {s : ℂ} (hs : 0 < s.re) :
    {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0} ⊆
      (parabolicGammaMulOp hs).essentialSpectrum ℂ := by
  have hpos_mem : ∀ t : ℝ, 0 < t →
      Complex.exp (-s * (t : ℂ)) ∈ (parabolicGammaMulOp hs).essentialSpectrum ℂ := by
    intro t ht
    set x₀ : ℝ := 2 * t
    have hx₀ : 0 < x₀ := by positivity
    set μ₀ : ℂ := Complex.exp (-s * (t : ℂ))
    have hμ₀_eq : gammaExpSymbol s x₀ = μ₀ := by
      rw [gammaExpSymbol, max_eq_left hx₀.le]
      dsimp only [x₀, μ₀]
      congr 1; push_cast; ring
    let a : ℕ → ℝ := fun k ↦ x₀ + 1 / ((k : ℝ) + 2)
    let b : ℕ → ℝ := fun k ↦ x₀ + 1 / ((k : ℝ) + 1)
    have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by dsimp [a]; positivity
    have hab : ∀ k : ℕ, a k < b k := fun k ↦ by
      dsimp [a, b]
      gcongr
      linarith
    have hdisj : Pairwise fun j k : ℕ ↦ Disjoint (Ioo (a j) (b j)) (Ioo (a k) (b k)) := by
      intro j k hjk
      rw [Set.disjoint_iff]
      rintro x ⟨hxj, hxk⟩
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · have hle : b k ≤ a j := by
          dsimp [a, b]
          have hnat : j + 2 ≤ k + 1 := by omega
          have h1 : (j : ℝ) + 2 ≤ (k : ℝ) + 1 := by exact_mod_cast hnat
          gcongr
        linarith [hxj.1, hxk.2]
      · exact hjk rfl
      · have hle : b j ≤ a k := by
          dsimp [a, b]
          have hnat : k + 2 ≤ j + 1 := by omega
          have h1 : (k : ℝ) + 2 ≤ (j : ℝ) + 1 := by exact_mod_cast hnat
          gcongr
        linarith [hxk.1, hxj.2]
    let ind : ℕ → Lp ℂ 2 (gammaMeasure 1 1) := fun k ↦
      indicatorConstLp 2 measurableSet_Ioo
        (gammaMeasure_Ioo_pos_and_lt_top (ha_nonneg k) (hab k)).2.ne (1 : ℂ)
    have hind_pos : ∀ k : ℕ, 0 < ‖ind k‖ := fun k ↦ by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
      have hm := gammaMeasure_Ioo_pos_and_lt_top (ha_nonneg k) (hab k)
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hm.1.ne' hm.2.ne) _
    let u : ℕ → Lp ℂ 2 (gammaMeasure 1 1) := fun k ↦ ((‖ind k‖⁻¹ : ℝ) : ℂ) • ind k
    have hu_orth : Orthonormal ℂ u := by
      rw [orthonormal_iff_ite]
      intro j k
      by_cases hjk : j = k
      · subst hjk
        have hnorm1 : ‖u j‖ = 1 := by
          dsimp only [u]
          rw [norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (hind_pos j).ne']
        rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, hnorm1]
        simp
      · rw [ite_eq_right hjk]
        dsimp only [u]
        rw [inner_smul_left, inner_smul_right]
        suffices ⟪ind j, ind k⟫_ℂ = 0 by rw [this, mul_zero, mul_zero]
        rw [L2.inner_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := gammaMeasure 1 1)
            (hs := measurableSet_Ioo (a := a j) (b := b j))
            (hμs := (gammaMeasure_Ioo_pos_and_lt_top (ha_nonneg j) (hab j)).2.ne) (c := (1 : ℂ)),
          indicatorConstLp_coeFn (p := 2) (μ := gammaMeasure 1 1)
            (hs := measurableSet_Ioo (a := a k) (b := b k))
            (hμs := (gammaMeasure_Ioo_pos_and_lt_top (ha_nonneg k) (hab k)).2.ne)
            (c := (1 : ℂ))] with x hxj hxk
        change ⟪ind j x, ind k x⟫_ℂ = 0
        rw [hxj, hxk]
        by_cases hmem : x ∈ Ioo (a j) (b j)
        · have hnot : x ∉ Ioo (a k) (b k) := Set.disjoint_left.mp (hdisj hjk) hmem
          simp [hmem, hnot]
        · simp [hmem]
    refine mem_essentialSpectrum_of_orthonormal_tendsto_zero (parabolicGammaMulOp hs) hu_orth ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hcont_δ⟩ := Metric.continuousAt_iff.mp
      ((continuous_gammaExpSymbol s).continuousAt (x := x₀)) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hbk_lt : 1 / ((k : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / δ < (k : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
      rwa [div_lt_iff₀ hδ, mul_comm] at h1
    have hpt_le : ∀ᵐ x ∂(gammaMeasure 1 1),
        ‖((parabolicGammaMulOp hs - μ₀ • (1 : _)) (u k)) x‖ ≤ (ε / 2) * ‖u k x‖ := by
      filter_upwards [coeFn_sub (parabolicGammaMulOp hs (u k)) (μ₀ • u k),
        multiplicationOperator_ae (gammaExpLpInfty hs) (u k),
        MemLp.coeFn_toLp (memLp_top_of_bound (continuous_gammaExpSymbol s).aestronglyMeasurable 1
          (Eventually.of_forall (norm_gammaExpSymbol_le_one hs))),
        coeFn_smul μ₀ (u k),
        coeFn_smul ((‖ind k‖⁻¹ : ℝ) : ℂ) (ind k),
        indicatorConstLp_coeFn (p := 2) (μ := gammaMeasure 1 1)
          (hs := measurableSet_Ioo (a := a k) (b := b k))
          (hμs := (gammaMeasure_Ioo_pos_and_lt_top (ha_nonneg k) (hab k)).2.ne)
          (c := (1 : ℂ))] with x hsub hmul hsym hsmul1 hsmul2 hind_fn
      rw [sub_apply, smul_apply, one_apply_eq_self, hsub, Pi.sub_apply, parabolicGammaMulOp,
        hmul, gammaExpLpInfty, hsym, hsmul1, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_mul,
        norm_mul]
      by_cases hx_mem : x ∈ Ioo (a k) (b k)
      · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hdist : dist x x₀ < δ := by
          have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
          rw [Real.dist_eq, abs_of_pos (by dsimp [a] at hx_mem; linarith [hx_mem.1, hpos_k])]
          linarith [hx_mem.2, hbk_lt]
        have hc := hcont_δ hdist
        rw [hμ₀_eq, _root_.dist_eq_norm] at hc
        exact hc.le
      · have hu0 : u k x = 0 := by
          rw [hsmul2, Pi.smul_apply, hind_fn, Set.indicator_of_notMem hx_mem, smul_zero]
        rw [hu0, _root_.norm_zero, mul_zero, mul_zero]
    have hnorm_le : ‖(parabolicGammaMulOp hs - μ₀ • (1 : _)) (u k)‖ ≤ (ε / 2) * ‖u k‖ := by
      refine (norm_le_norm_of_ae_le (g := ((ε / 2 : ℝ) : ℂ) • u k) ?_).trans_eq ?_
      · filter_upwards [hpt_le, coeFn_smul ((ε / 2 : ℝ) : ℂ) (u k)] with x hx hsm
        rw [hsm, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
        exact hx
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
    rw [hu_orth.1 k, mul_one] at hnorm_le
    exact hnorm_le.trans_lt (half_lt_self hε)
  have hclosed : IsClosed ((parabolicGammaMulOp hs).essentialSpectrum ℂ) :=
    (ContinuousLinearMap.isCompact_essentialSpectrum (parabolicGammaMulOp hs)).isClosed
  rintro w (⟨t, ht, rfl⟩ | rfl)
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hlim : Tendsto (fun n : ℕ ↦ Complex.exp (-s * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)))
          atTop (𝓝 (Complex.exp (-s * ((0 : ℝ) : ℂ)))) := by
        refine (Complex.continuous_exp.tendsto _).comp (Tendsto.const_mul (-s) ?_)
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact hclosed.mem_of_tendsto hlim
        (Eventually.of_forall fun n ↦ hpos_mem _ (by positivity))
    · exact hpos_mem t ht_pos
  · have hlim : Tendsto (fun n : ℕ ↦ Complex.exp (-s * (((n : ℝ) + 1 : ℝ) : ℂ)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hfn : (fun n : ℕ ↦ ‖Complex.exp (-s * (((n : ℝ) + 1 : ℝ) : ℂ))‖) =
          fun n : ℕ ↦ Real.exp (-s.re * ((n : ℝ) + 1)) := by
        ext n; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
      rw [hfn]
      exact Real.tendsto_exp_atBot.comp
        (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
          tendsto_const_nhds).const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
    exact hclosed.mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ hpos_mem _ (by positivity))

/-- Exact Fredholm essential spectrum of `PaperLib.MeasureTheory.Lp.parabolicGammaMulOp`
(`0 < s.re`). -/
protected theorem essentialSpectrum_parabolicGammaMulOp {s : ℂ} (hs : 0 < s.re) :
    (parabolicGammaMulOp hs).essentialSpectrum ℂ =
      {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0} :=
  Subset.antisymm (essentialSpectrum_parabolicGammaMulOp_subset hs)
    (spiral_subset_essentialSpectrum_parabolicGammaMulOp hs)

end PaperLib.MeasureTheory.Lp

/-! ### 3. Laguerre–Cayley Unitary Equivalence and Essential Spectrum of `C_{parabolicLinFrac s}` -/

namespace PaperLib.HardySpace

open _root_.Complex _root_.TauCeti _root_.TauCeti.HardySpace PaperLib.Complex
  PaperLib.MeasureTheory.Lp

section LaguerreCayleyEquiv

private def lpAlternatingSignEquiv :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun c := ⟨fun n ↦ (-1 : ℂ) ^ n * c n,
    memℓp_gen (by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp c).summable (by norm_num))⟩
  map_add' x y := by ext n; simp [mul_add]; rfl
  map_smul' a x := by ext n; simp [mul_left_comm]
  invFun c := ⟨fun n ↦ (-1 : ℂ) ^ n * c n,
    memℓp_gen (by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp c).summable (by norm_num))⟩
  left_inv x := by
    ext n
    change (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * x n) = x n
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  right_inv x := by
    ext n
    change (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * x n) = x n
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  norm_map' x := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (⟨fun n ↦ (-1 : ℂ) ^ n * x n, memℓp_gen (by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp x).summable (by norm_num))⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul] at h1 h2
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp (h2.trans h1.symm)

/-- **Laguerre–Cayley unitary equivalence** between `Lp ℂ 2 (gammaMeasure 1 1)` and `HardySpace`,
mapping the `n`-th orthonormal Laguerre polynomial `laguerreHilbertBasis ℂ one_pos one_pos n` to
`(-1 : ℂ) ^ n • hardyBasis n`. -/
def laguerreCayleyEquiv : Lp ℂ 2 (gammaMeasure 1 1) ≃ₗᵢ[ℂ] HardySpace :=
  (Polynomial.laguerreHilbertBasis ℂ one_pos one_pos).repr.trans
    (lpAlternatingSignEquiv.trans hardyBasis.repr.symm)

/-- Action of `laguerreCayleyEquiv` on the Laguerre Hilbert basis of `Lp ℂ 2 (gammaMeasure 1 1)`. -/
@[simp]
theorem laguerreCayleyEquiv_laguerreHilbertBasis (n : ℕ) :
    laguerreCayleyEquiv (Polynomial.laguerreHilbertBasis ℂ one_pos one_pos n) =
      (-1 : ℂ) ^ n • hardyBasis n := by
  apply hardyBasis.repr.injective
  ext k
  simp only [laguerreCayleyEquiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, HilbertBasis.repr_self, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  change (-1 : ℂ) ^ k * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) k =
    (-1 : ℂ) ^ n * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) k
  rw [lp.single_apply]
  by_cases hkn : k = n
  · subst hkn; rfl
  · simp [Pi.single_eq_of_ne hkn]

private lemma re_div_one_sub_gt_neg_half {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    -1 / 2 < (z / (1 - z)).re := by
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 - z ≠ 0 := fun h0 ↦ hz_norm.ne (by rw [← sub_eq_zero.mp h0, norm_one])
  have hcay : 1 + 2 * (z / (1 - z)) = (1 + z) / (1 - z) := by field_simp [h1z]; ring
  have hcay_re : 0 < ((1 + z) / (1 - z)).re := by
    rw [_root_.Complex.div_re]
    have hden : 0 < _root_.Complex.normSq (1 - z) := _root_.Complex.normSq_pos.mpr h1z
    have hnum : (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im = 1 - ‖z‖ ^ 2 := by
      simp only [_root_.Complex.add_re, _root_.Complex.one_re, _root_.Complex.sub_re,
        _root_.Complex.add_im, _root_.Complex.one_im, zero_add, _root_.Complex.sub_im, zero_sub,
        _root_.Complex.sq_norm, _root_.Complex.normSq_apply]
      ring
    rw [← add_div, hnum]
    exact div_pos (by nlinarith [norm_nonneg z]) hden
  have hre_eq := congrArg _root_.Complex.re hcay
  simp only [_root_.Complex.add_re, _root_.Complex.one_re, _root_.Complex.mul_re] at hre_eq
  norm_num at hre_eq
  linarith

private lemma memLp_cexp_neg_div_one_sub {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    MemLp (fun x : ℝ ↦ _root_.Complex.exp (-starRingEnd ℂ (z / (1 - z)) * (x : ℂ)))
      2 (gammaMeasure 1 1) := by
  set u : ℂ := z / (1 - z)
  have hu : -1 / 2 < u.re := re_div_one_sub_gt_neg_half hz
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ _root_.Complex.exp (-starRingEnd ℂ u * (x : ℂ))) (gammaMeasure 1 1) :=
    (_root_.Complex.continuous_exp.comp
      (continuous_const.mul _root_.Complex.continuous_ofReal)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure one_pos one_pos
    (t := -2 * u.re) (by linarith)).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [_root_.Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp [_root_.Complex.mul_re]
  ring

/-- **Holomorphic Laplace disk representation of `laguerreCayleyEquiv`**: for every
`g : Lp ℂ 2 (gammaMeasure 1 1)` and `z ∈ Metric.ball (0 : ℂ) 1`,
`(laguerreCayleyEquiv g).diskFunction z =
  (1 - z)⁻¹ * ∫ x : ℝ, Complex.exp (-(z / (1 - z)) * (x : ℂ)) * g x ∂(gammaMeasure 1 1)`. -/
theorem diskFunction_laguerreCayleyEquiv (g : Lp ℂ 2 (gammaMeasure 1 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (laguerreCayleyEquiv g).diskFunction z =
      (1 - z)⁻¹ * ∫ x : ℝ, _root_.Complex.exp (-(z / (1 - z)) * (x : ℂ)) * g x
        ∂(gammaMeasure 1 1) := by
  set bLag := Polynomial.laguerreHilbertBasis ℂ one_pos one_pos
  set u : ℂ := z / (1 - z)
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 - z ≠ 0 := fun h0 ↦ hz_norm.ne (by rw [← sub_eq_zero.mp h0, norm_one])
  have hu_re : -1 < u.re := by linarith [re_div_one_sub_gt_neg_half hz]
  let kLp : Lp ℂ 2 (gammaMeasure 1 1) := (memLp_cexp_neg_div_one_sub hz).toLp _
  let L₁ : Lp ℂ 2 (gammaMeasure 1 1) →L[ℂ] ℂ :=
    (diskEvaluation ⟨z, hz⟩).comp laguerreCayleyEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  let L₂ : Lp ℂ 2 (gammaMeasure 1 1) →L[ℂ] ℂ := (1 - z)⁻¹ • innerSL ℂ kLp
  have hL₂_apply : ∀ f : Lp ℂ 2 (gammaMeasure 1 1),
      L₂ f = (1 - z)⁻¹ * ∫ x : ℝ, _root_.Complex.exp (-u * (x : ℂ)) * f x
        ∂(gammaMeasure 1 1) := fun f ↦ by
    simp only [L₂, smul_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_cexp_neg_div_one_sub hz).coeFn_toLp] with x hkx
    change ⟪kLp x, f x⟫_ℂ = _root_.Complex.exp (-u * (x : ℂ)) * f x
    rw [hkx, RCLike.inner_apply]
    have hconj : starRingEnd ℂ (_root_.Complex.exp (-starRingEnd ℂ u * (x : ℂ))) =
        _root_.Complex.exp (-u * (x : ℂ)) := by
      rw [← _root_.Complex.exp_conj]
      congr 1
      simp
    rw [hconj, mul_comm]
  have hL : L₁ = L₂ := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr bLag.dense_span) ?_
    rintro _ ⟨n, rfl⟩
    have hL₁_bn : L₁ (bLag n) = (-1 : ℂ) ^ n * z ^ n := by
      simp only [L₁, bLag, ContinuousLinearMap.comp_apply, diskEvaluation_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        laguerreCayleyEquiv_laguerreHilbertBasis, diskFunction_smul, diskFunction_hardyBasis]
    rw [hL₁_bn, hL₂_apply]
    have hint_eq : (∫ x : ℝ, _root_.Complex.exp (-u * (x : ℂ)) * bLag n x ∂(gammaMeasure 1 1)) =
        ∫ x : ℝ, _root_.Complex.exp (-u * (x : ℂ)) *
          (((Polynomial.orthonormalLaguerrePoly 1 1 n).eval x : ℝ) : ℂ) ∂(gammaMeasure 1 1) := by
      refine integral_congr_ae ?_
      filter_upwards [Polynomial.coeFn_laguerreHilbertBasis ℂ one_pos one_pos n] with x hx
      dsimp only [bLag]
      rw [hx, Algebra.algebraMap_eq_smul_one, _root_.Complex.real_smul, mul_one]
    rw [hint_eq,
      Polynomial.integral_cexp_neg_mul_orthonormalLaguerrePoly_gammaMeasure one_pos one_pos hu_re n]
    have hch : Ring.choose ((n : ℝ) + 1 - 1) n = 1 := by
      rw [add_sub_cancel_right, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
    have h1u : (1 : ℂ) + u = (1 - z)⁻¹ := by dsimp [u]; field_simp [h1z]; ring
    have hdiv_u : u / ((1 : ℂ) + u) = z := by
      rw [h1u]; dsimp [u]; field_simp [h1z]
    have hdiv_1 : (1 : ℂ) / ((1 : ℂ) + u) = 1 - z := by rw [h1u, one_div, inv_inv]
    rw [_root_.Complex.ofReal_one, hch, Real.sqrt_one, _root_.Complex.ofReal_one, mul_one, hdiv_u,
      hdiv_1, _root_.Complex.cpow_one]
    field_simp [h1z]
  simpa only [L₁, ContinuousLinearMap.comp_apply, diskEvaluation_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    hL₂_apply] using DFunLike.congr_fun hL g

end LaguerreCayleyEquiv

section ModelEssentialSpectrum

/-- **Unitary intertwining of the weighted parabolic linear-fractional model**: under
`laguerreCayleyEquiv`, `W_{parabolicModelWeight s, parabolicLinFrac s}` (`0 < s.re`) acts on
`Lp ℂ 2 (gammaMeasure 1 1)` via `PaperLib.MeasureTheory.Lp.parabolicGammaMulOp`. -/
theorem weightedCompositionOp_parabolicModelWeight_laguerreCayleyEquiv {s : ℂ} (hs : 0 < s.re)
    (g : Lp ℂ 2 (gammaMeasure 1 1)) :
    weightedCompositionOp (parabolicModelWeight s)
        (isBoundedHolomorphicOn_parabolicModelWeight hs)
        (parabolicLinFrac s)
        (isEssentiallyLinearFractional_parabolicLinFrac hs).differentiableOn
        (isEssentiallyLinearFractional_parabolicLinFrac hs).mapsTo
        (laguerreCayleyEquiv g) =
      laguerreCayleyEquiv (parabolicGammaMulOp hs g) := by
  rw [← sub_eq_zero, ← (weightedCompositionOp _ _ _ _ _ _ - _).eqOn_diskFunction_zero_iff]
  intro z hz
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw : parabolicLinFrac s z ∈ ball (0 : ℂ) 1 :=
    (isEssentiallyLinearFractional_parabolicLinFrac hs).mapsTo hz
  have h1z : 1 - z ≠ 0 := fun h0 ↦ hz_norm.ne (by rw [← sub_eq_zero.mp h0, norm_one])
  have h1w : 1 - parabolicLinFrac s z ≠ 0 := fun h0 ↦
    (mem_ball_zero_iff.mp hw).ne (by rw [← sub_eq_zero.mp h0, norm_one])
  have hden_ne : (s + 2) - s * z ≠ 0 := fun h0 ↦ by
    have hq := (isBoundedHolomorphicOn_parabolicModelWeight hs).differentiableOn z hz
    have hlt : ‖s * z‖ ≤ ‖s‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg s) hz_norm.le
    have hlt2 : ‖s‖ < ‖s + 2‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
      simp only [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, _root_.Complex.add_re,
        _root_.Complex.add_im]
      norm_num; linarith)
    have htri := norm_sub_norm_le (s + 2) (s * z)
    rw [h0, norm_zero] at htri
    linarith
  have hpref :
      parabolicModelWeight s z * (1 - parabolicLinFrac s z)⁻¹ = (1 - z)⁻¹ := by
    have h1_sub : 1 - parabolicLinFrac s z = 2 * (1 - z) / ((s + 2) - s * z) := by
      rw [parabolicLinFrac_def]
      field_simp [hden_ne]
      ring
    rw [parabolicModelWeight_def, h1_sub, inv_div]
    field_simp [hden_ne, h1z]
  have hu_shift : parabolicLinFrac s z / (1 - parabolicLinFrac s z) =
      z / (1 - z) + s / 2 := by
    have hcay := cayley_parabolicLinFrac hs hz
    have hrel1 : (1 + parabolicLinFrac s z) / (1 - parabolicLinFrac s z) =
        1 + 2 * (parabolicLinFrac s z / (1 - parabolicLinFrac s z)) := by
      field_simp [h1w]; ring
    have hrel2 : (1 + z) / (1 - z) = 1 + 2 * (z / (1 - z)) := by
      field_simp [h1z]; ring
    rw [hrel1, hrel2] at hcay
    linear_combination hcay / 2
  rw [sub_eq_add_neg, diskFunction_add _ _ hz_norm, ← neg_one_smul ℂ (laguerreCayleyEquiv _),
    diskFunction_smul, neg_one_mul, ← sub_eq_add_neg, Pi.zero_apply,
    diskFunction_weightedCompositionOp _ _ _ _ hz,
    diskFunction_laguerreCayleyEquiv g hw,
    diskFunction_laguerreCayleyEquiv (parabolicGammaMulOp hs g) hz,
    ← mul_assoc, hpref, hu_shift]
  suffices (∫ x : ℝ, _root_.Complex.exp (-(z / (1 - z) + s / 2) * (x : ℂ)) * g x
      ∂(gammaMeasure 1 1)) =
      ∫ x : ℝ, _root_.Complex.exp (-(z / (1 - z)) * (x : ℂ)) * (parabolicGammaMulOp hs g) x
        ∂(gammaMeasure 1 1) by
    rw [this, sub_self]
  refine integral_congr_ae ?_
  filter_upwards [parabolicGammaMulOp_ae hs g] with x hx
  rw [hx, show -(z / (1 - z) + s / 2) * (x : ℂ) =
      -(z / (1 - z)) * (x : ℂ) + (-(s / 2) * (x : ℂ)) by ring,
    _root_.Complex.exp_add]
  ring

private lemma essentialSpectrum_equiv_conj
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : E ≃L[ℂ] F) (M : E →L[ℂ] E) (W : F →L[ℂ] F)
    (hinter : ∀ g : E, W (e g) = e (M g)) :
    W.essentialSpectrum ℂ = M.essentialSpectrum ℂ := by
  ext μ
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, ContinuousLinearMap.mem_essentialSpectrum_iff,
    not_iff_not]
  have hshift : W - μ • (1 : F →L[ℂ] F) =
      (e : E →L[ℂ] F).comp ((M - μ • (1 : E →L[ℂ] E)).comp (e.symm : F →L[ℂ] E)) := by
    ext1 y
    have hy := hinter (e.symm y)
    rw [e.apply_symm_apply] at hy
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
      ContinuousLinearEquiv.coe_coe, map_sub, map_smul, e.apply_symm_apply, hy]
  rw [hshift]
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_equiv e.symm).equiv_comp e⟩
  convert (h.comp_equiv e).equiv_comp e.symm using 1
  ext1 x
  simp [e.symm_apply_apply]

/-- **Exact Fredholm essential spectrum of `C_{parabolicLinFrac s}`** (`0 < s.re`):
`(compositionOp (PaperLib.Complex.parabolicLinFrac s) ...).essentialSpectrum ℂ =
  {e^{-s t} : t ≥ 0} ∪ {0}`. -/
theorem essentialSpectrum_compositionOp_parabolicLinFrac {s : ℂ} (hs : 0 < s.re) :
    (compositionOp (parabolicLinFrac s)
      (isEssentiallyLinearFractional_parabolicLinFrac hs).differentiableOn
      (isEssentiallyLinearFractional_parabolicLinFrac hs).mapsTo).essentialSpectrum ℂ =
      {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = _root_.Complex.exp (-s * (t : ℂ))} ∪ {0} := by
  have hφ := isEssentiallyLinearFractional_parabolicLinFrac hs
  have hfix : Tendsto (parabolicLinFrac s) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1) := by
    have hc : ContinuousAt (parabolicLinFrac s) 1 :=
      (funext (parabolicLinFrac_def s)).symm ▸
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
          (by rw [show (s + 2) - s * (1 : ℂ) = 2 by ring]; exact two_ne_zero))
    simpa only [parabolicLinFrac_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hq_cont : ContinuousWithinAt (parabolicModelWeight s)
      (insert (1 : ℂ) (ball (0 : ℂ) 1)) 1 := by
    have hc : ContinuousAt (parabolicModelWeight s) 1 :=
      (funext (parabolicModelWeight_def s)).symm ▸
        (continuousAt_const.div
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
          (by rw [show (s + 2) - s * (1 : ℂ) = 2 by ring]; exact two_ne_zero))
    exact hc.continuousWithinAt
  have hess_eq := essentialSpectrum_weightedCompositionOp_eq hφ hfix
    (isBoundedHolomorphicOn_parabolicModelWeight hs) hq_cont
  rw [parabolicModelWeight_one, one_smul] at hess_eq
  rw [← hess_eq,
    essentialSpectrum_equiv_conj laguerreCayleyEquiv.toContinuousLinearEquiv
      (parabolicGammaMulOp hs) _
      (weightedCompositionOp_parabolicModelWeight_laguerreCayleyEquiv hs),
    PaperLib.MeasureTheory.Lp.essentialSpectrum_parabolicGammaMulOp hs]

end ModelEssentialSpectrum

end PaperLib.HardySpace
