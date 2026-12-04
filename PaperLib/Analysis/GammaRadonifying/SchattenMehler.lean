/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.GaussianKConvexity
public import PaperLib.Analysis.GammaRadonifying.SchattenDuality

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Holomorphic Mehler Semigroup on Finite-Rank Schatten Simple Functions

This module extends the scalar complex Mehler semigroup `TauCeti.complexMehlerL2` on
`L²(stdGaussian (EuclideanSpace ℝ ι))` to vector-valued simple functions
(`PaperLib.complexMehlerSimpleFunc`) and proves its `L²(stdGaussian; S^p(K))` contraction along
Pisier's lens curves (`1 < p < ∞`) via analytic singular-value interpolation
(`TauCeti.svdAnalyticFamily`), Bochner–Schatten `L²` trace norming
(`TauCeti.norm_L2_schatten_le_of_trace_pairing`), and Hadamard's three-lines theorem. All results
are proved under standard Lean axioms.

## Main definitions

* `PaperLib.complexMehlerSimpleFunc`: action of the scalar complex Mehler semigroup on
  vector-valued simple functions taking values in a complex normed space `E`.

## Main results

* `PaperLib.coeFn_stdGaussianHermiteBasis_single`: single-coordinate Hermite basis vector equals
  the linear coordinate `g ↦ (g idx : ℂ)` almost everywhere.
* `PaperLib.integral_pisierLensCurve_inner_complexMehlerL2`: lens-contour integral of radius
  `r ∈ (0, 1)` extracting the degree-1 Hermite projection in `L²(stdGaussian)`.
* `PaperLib.complexMehlerSimpleFunc_def`: definitional unfolding of
  `PaperLib.complexMehlerSimpleFunc`.
* `PaperLib.exists_schattenEnd_memLp_complexMehlerSimpleFunc`: `L²(stdGaussian; S^b(K))` lift of
  `PaperLib.complexMehlerSimpleFunc` for finite-rank operator-valued simple functions.
* `PaperLib.integral_sq_gauge_schatten_complexMehlerSimpleFunc_ofReal_le`: real Mehler
  `L²(stdGaussian; S^b(K))` contraction for `|r| ≤ 1` and `b ≥ 1`.
* `PaperLib.integral_sq_gauge_schatten_two_complexMehlerSimpleFunc_le`: complex Mehler
  `L²(stdGaussian; S^2(K))` contraction for `‖w‖ ≤ 1`.
* `PaperLib.L2_complexMehlerSimpleFunc_lens_le`: Hadamard three-lines `L²(stdGaussian; S^p(K))`
  contraction along Pisier's lens curves `TauCeti.pisierLensCurve ε (π θ / 2) φ`.

## References

* G. Pisier, *Holomorphic semi-groups and the geometry of Banach spaces*, Ann. of Math. **115**
  (1982), 375–392, DOI: 10.2307/1971396.
* B. Simon, *Trace Ideals and Their Applications*, 2nd ed., Math. Surveys Monogr. **120**, AMS
  (2010), DOI: 10.1090/surv/120.
* T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Vol. II,
  Springer (2017), DOI: 10.1007/978-3-319-69808-3.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory
  Real Set TauCeti
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology lp

namespace PaperLib

section SchattenMehler

private lemma holderConjugate_inv_sum_sm {p q : ℝ} (hpq : p.HolderConjugate q) :
    1 / p + 1 / q = 1 := by
  simpa only [one_div] using hpq.inv_add_inv_eq_one

private lemma toCLM_sum_sm {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {p : ℝ} {hp : 1 ≤ p} {ι : Type*} (s : Finset ι)
    (f : ι → SchattenEnd ℂ K p hp) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
  rw [← OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ OperatorGauge.Carrier.toContinuousLinearMapL_apply (f i)

private lemma eLpNorm_two_eq_ofReal_sqrt_sm {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal √(∫ g, ‖f g‖ ^ 2 ∂μ) := by
  have hint : Integrable (fun g ↦ ‖f g‖ ^ 2) μ := hf.integrable_norm_pow two_ne_zero
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  congr 1
  exact lintegral_congr fun g ↦ by
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Single-coordinate Hermite multi-index `Pi.single idx 1` represents `g ↦ (g idx : ℂ)`. -/
theorem coeFn_stdGaussianHermiteBasis_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (idx : ι) :
    ⇑(stdGaussianHermiteBasis ι (Pi.single idx 1)) =ᵐ[
      stdGaussian (EuclideanSpace ℝ ι)]
      fun g : EuclideanSpace ℝ ι ↦ (g idx : ℂ) := by
  filter_upwards [coeFn_stdGaussianHermiteBasis (ι := ι) (Pi.single idx 1)] with g hg
  rw [hg, Finset.prod_eq_single idx]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi, Polynomial.hermite_zero]
  · intro h; exact absurd (Finset.mem_univ idx) h

private lemma multiDeg_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) :
    multiDeg a = 1 ↔ ∃ idx : ι, a = Pi.single idx 1 := by
  rw [multiDeg_def]
  constructor
  · intro hsum
    obtain ⟨idx, -, hpos⟩ : ∃ idx ∈ (Finset.univ : Finset ι), 0 < a idx := by
      by_contra h0
      push Not at h0
      have : ∑ i : ι, a i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h0 i (Finset.mem_univ i))
      omega
    refine ⟨idx, funext fun i ↦ ?_⟩
    by_cases hi : i = idx
    · subst hi
      have hle : a i ≤ ∑ j : ι, a j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simp only [Pi.single_eq_same]; omega
    · simp only [Pi.single_eq_of_ne hi]
      have hpair : a idx + a i ≤ ∑ j : ι, a j := by
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := a) (s := {idx, i})
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ ↦ Nat.zero_le _)
        rwa [Finset.sum_pair (Ne.symm hi)] at hsub
      omega
  · rintro ⟨idx, rfl⟩
    rw [Finset.sum_eq_single idx]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ idx) h

/-- Lens-contour extraction of the degree-1 Hermite projection in
`L²(stdGaussian (EuclideanSpace ℝ ι))` along Pisier's lens curves of radius `r ∈ (0, 1)`. -/
theorem integral_pisierLensCurve_inner_complexMehlerL2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r α : ℝ} (hr : r ∈ Set.Ioo 0 1) (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    (u f : Lp ℂ 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    (∫ φ in (0 : ℝ)..(Real.pi / 2),
        (pisierLensCurve r α φ ^ 2)⁻¹ * deriv (pisierLensCurve r α) φ *
          ⟪u, complexMehlerL2 ι (pisierLensCurve r α φ) f⟫_ℂ) +
      (∫ φ in (0 : ℝ)..(Real.pi / 2),
        (pisierLensCurve (-r) α φ ^ 2)⁻¹ * deriv (pisierLensCurve (-r) α) φ *
          ⟪u, complexMehlerL2 ι (pisierLensCurve (-r) α φ) f⟫_ℂ) =
      -(2 * (Real.pi : ℂ) * Complex.I) *
        ∑ idx : ι,
          conj ((stdGaussianHermiteBasis ι).repr u (Pi.single idx 1)) *
            (stdGaussianHermiteBasis ι).repr f (Pi.single idx 1) := by
  let b := stdGaussianHermiteBasis ι
  let c : (ι → ℕ) → ℂ := fun a ↦ conj (b.repr u a) * b.repr f a
  let γp0 := pisierLensCurve (1 / 2) α
  let γm0 := pisierLensCurve (-1 / 2) α
  let dγp0 : ℝ → ℂ := fun φ ↦
    -(2 : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ)) /
      ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2
  let dγm0 : ℝ → ℂ := fun φ ↦ -dγp0 φ
  let c_r : ℂ := ((2 * r : ℝ) : ℂ)
  let γp := pisierLensCurve r α
  let γm := pisierLensCurve (-r) α
  let dγp : ℝ → ℂ := fun φ ↦ c_r * dγp0 φ
  let dγm : ℝ → ℂ := fun φ ↦ c_r * dγm0 φ
  have hpi2_nn : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have huIcc : uIcc (0 : ℝ) (Real.pi / 2) = Set.Icc 0 (Real.pi / 2) := uIcc_of_le hpi2_nn
  have hc_r_ne : c_r ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hr.1])
  have hc_r_norm : ‖c_r‖ = 2 * r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
  have hγp_scale (φ : ℝ) : γp φ = c_r * γp0 φ := by
    simp only [γp, γp0, c_r, pisierLensCurve_def]; push_cast; ring
  have hγm_scale (φ : ℝ) : γm φ = c_r * γm0 φ := by
    simp only [γm, γm0, c_r, pisierLensCurve_def]; push_cast; ring
  have hdγp_eq (φ : ℝ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
      deriv (pisierLensCurve r α) φ = dγp φ := by
    rw [(hasDerivAt_pisierLensCurve r α φ hα hφ).deriv]
    dsimp only [dγp, c_r, dγp0]; push_cast; ring
  have hdγm_eq (φ : ℝ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
      deriv (pisierLensCurve (-r) α) φ = dγm φ := by
    rw [(hasDerivAt_pisierLensCurve (-r) α φ hα hφ).deriv]
    dsimp only [dγm, c_r, dγm0, dγp0]; push_cast; ring
  have hderiv_congr_p :
      ∫ φ in (0 : ℝ)..(Real.pi / 2),
          (pisierLensCurve r α φ ^ 2)⁻¹ * deriv (pisierLensCurve r α) φ *
            ⟪u, complexMehlerL2 ι (pisierLensCurve r α φ) f⟫_ℂ =
        ∫ φ in (0 : ℝ)..(Real.pi / 2),
          (γp φ ^ 2)⁻¹ * dγp φ * ⟪u, complexMehlerL2 ι (γp φ) f⟫_ℂ :=
    intervalIntegral.integral_congr fun φ hφ ↦ by rw [hdγp_eq φ (huIcc ▸ hφ)]
  have hderiv_congr_m :
      ∫ φ in (0 : ℝ)..(Real.pi / 2),
          (pisierLensCurve (-r) α φ ^ 2)⁻¹ * deriv (pisierLensCurve (-r) α) φ *
            ⟪u, complexMehlerL2 ι (pisierLensCurve (-r) α φ) f⟫_ℂ =
        ∫ φ in (0 : ℝ)..(Real.pi / 2),
          (γm φ ^ 2)⁻¹ * dγm φ * ⟪u, complexMehlerL2 ι (γm φ) f⟫_ℂ :=
    intervalIntegral.integral_congr fun φ hφ ↦ by rw [hdγm_eq φ (huIcc ▸ hφ)]
  rw [hderiv_congr_p, hderiv_congr_m]
  have hsumm : Summable fun a ↦ ‖c a‖ := by
    have hu_s : Summable fun a ↦ ‖b.repr u a‖ ^ 2 := by
      simpa only [HilbertBasis.repr_apply_apply] using b.summable_norm_sq_inner u
    have hf_s : Summable fun a ↦ ‖b.repr f a‖ ^ 2 := by
      simpa only [HilbertBasis.repr_apply_apply] using b.summable_norm_sq_inner f
    refine (hu_s.add hf_s).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun a ↦ ?_
    dsimp only [c, Pi.add_apply]; rw [norm_mul, Complex.norm_conj]
    linarith [sq_nonneg (‖b.repr u a‖ - ‖b.repr f a‖),
      mul_nonneg (norm_nonneg (b.repr u a)) (norm_nonneg (b.repr f a))]
  set r_min : ℝ := r * √((1 - Real.cos α) / 2)
  have hr_min_pos : 0 < r_min := by
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
    have hcos_lt1 : Real.cos α < 1 := by
      nlinarith [Real.cos_sq_add_sin_sq α, sq_pos_of_pos hsin_pos]
    exact mul_pos hr.1 (Real.sqrt_pos.2 (by linarith))
  have hγp_bounds (φ : ℝ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
      r_min ≤ ‖γp φ‖ ∧ ‖γp φ‖ ≤ r ∧ ‖dγp φ‖ ≤ 2 * r := by
    have hb := pisierLensCurve_bounds hα hφ
    have hd0 := norm_deriv_pisierLensCurve_le hα hφ
    refine ⟨?_, ?_, ?_⟩
    · rw [hγp_scale φ, norm_mul, hc_r_norm]; nlinarith [hb.2.2.2.1, hr.1]
    · rw [hγp_scale φ, norm_mul, hc_r_norm]; nlinarith [hb.2.2.2.2, hr.1]
    · dsimp only [dγp]; rw [norm_mul, hc_r_norm]; nlinarith [hd0, hr.1]
  have hγm_eq (φ : ℝ) : γm φ = -γp φ := pisierLensCurve_neg r α φ
  have hdγm_neg (φ : ℝ) : dγm φ = -dγp φ := by dsimp only [dγm, dγp, dγm0]; ring
  have hinner_tsum (w : ℂ) (hw : ‖w‖ ≤ 1) :
      ⟪u, complexMehlerL2 ι w f⟫_ℂ = ∑' a, c a * w ^ multiDeg a := by
    rw [(b.repr.inner_map_map u (complexMehlerL2 ι w f)).symm, lp.inner_eq_tsum]
    refine tsum_congr fun a ↦ ?_
    have hcoeff : b.repr (complexMehlerL2 ι w f) a = w ^ multiDeg a * b.repr f a := by
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
      exact inner_stdGaussianHermiteBasis_complexMehlerL2 hw a f
    dsimp only [c]; rw [RCLike.inner_apply, hcoeff]; ring
  have hdγp0_cont : ContinuousOn dγp0 (Set.Icc 0 (Real.pi / 2)) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun φ hφ ↦
      pow_ne_zero 2 (pisierLensCurve_bounds hα hφ).2.2.1
  have hdγp_cont : ContinuousOn dγp (Set.Icc 0 (Real.pi / 2)) :=
    continuousOn_const.mul hdγp0_cont
  have hγp_cont : ContinuousOn γp (Set.Icc 0 (Real.pi / 2)) :=
    fun φ hφ ↦ (hasDerivAt_pisierLensCurve r α φ hα hφ).continuousAt.continuousWithinAt
  have hswap (γ dγ : ℝ → ℂ) (hcont : ContinuousOn γ (Set.Icc 0 (Real.pi / 2)))
      (hd_cont : ContinuousOn dγ (Set.Icc 0 (Real.pi / 2)))
      (hbd : ∀ φ ∈ Set.Icc 0 (Real.pi / 2), r_min ≤ ‖γ φ‖ ∧ ‖γ φ‖ ≤ r ∧ ‖dγ φ‖ ≤ 2 * r) :
      (∫ φ in (0 : ℝ)..(Real.pi / 2),
          (γ φ ^ 2)⁻¹ * dγ φ * ⟪u, complexMehlerL2 ι (γ φ) f⟫_ℂ) =
        ∑' a, c a * ∫ φ in (0 : ℝ)..(Real.pi / 2), (γ φ ^ 2)⁻¹ * dγ φ * γ φ ^ multiDeg a := by
    have hcongr : ∫ φ in (0 : ℝ)..(Real.pi / 2),
          (γ φ ^ 2)⁻¹ * dγ φ * ⟪u, complexMehlerL2 ι (γ φ) f⟫_ℂ =
        ∫ φ in (0 : ℝ)..(Real.pi / 2),
          ∑' a, c a * ((γ φ ^ 2)⁻¹ * dγ φ * γ φ ^ multiDeg a) := by
      refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      rw [huIcc] at hφ
      rw [hinner_tsum (γ φ) ((hbd φ hφ).2.1.trans hr.2.le), ← tsum_mul_left]
      exact tsum_congr fun a ↦ by ring
    rw [hcongr, intervalIntegral.integral_of_le hpi2_nn]
    let μI := volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))
    have : IsFiniteMeasure μI := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    have hterm_cont (a : ι → ℕ) :
        ContinuousOn (fun φ ↦ c a * ((γ φ ^ 2)⁻¹ * dγ φ * γ φ ^ multiDeg a))
          (Set.Icc 0 (Real.pi / 2)) := by
      refine continuousOn_const.mul (((hcont.pow 2).inv₀ (fun φ hφ h0 ↦ ?_) |>.mul hd_cont).mul
        (hcont.pow _))
      have hge := (hbd φ hφ).1
      change γ φ ^ 2 = 0 at h0
      rw [pow_eq_zero_iff two_ne_zero] at h0
      rw [h0, norm_zero] at hge; linarith
    have hbound_a (a : ι → ℕ) :
        ∀ᵐ φ ∂μI,
          ‖c a * ((γ φ ^ 2)⁻¹ * dγ φ * γ φ ^ multiDeg a)‖ ≤ (r_min ^ 2)⁻¹ * (2 * r) * ‖c a‖ := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine .of_forall fun φ hφ ↦ ?_
      have hφ_cc : φ ∈ Set.Icc 0 (Real.pi / 2) := ⟨hφ.1.le, hφ.2⟩
      obtain ⟨hge, hle, hdle⟩ := hbd φ hφ_cc
      have hinv_le : ‖(γ φ ^ 2)⁻¹‖ ≤ (r_min ^ 2)⁻¹ := by
        rw [norm_inv, norm_pow]
        exact inv_anti₀ (sq_pos_of_pos hr_min_pos) (pow_le_pow_left₀ hr_min_pos.le hge 2)
      have hpow_le : ‖γ φ ^ multiDeg a‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hle.trans hr.2.le)
      have hmid : ‖(γ φ ^ 2)⁻¹ * dγ φ * γ φ ^ multiDeg a‖ ≤ (r_min ^ 2)⁻¹ * (2 * r) := by
        rw [norm_mul, norm_mul]
        have hr2_nn : 0 ≤ (r_min ^ 2)⁻¹ * (2 * r) :=
          mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (by linarith [hr.1])
        calc ‖(γ φ ^ 2)⁻¹‖ * ‖dγ φ‖ * ‖γ φ ^ multiDeg a‖
            ≤ (r_min ^ 2)⁻¹ * (2 * r) * 1 := by gcongr
          _ = (r_min ^ 2)⁻¹ * (2 * r) := mul_one _
      calc ‖c a * ((γ φ ^ 2)⁻¹ * dγ φ * γ φ ^ multiDeg a)‖
          = ‖(γ φ ^ 2)⁻¹ * dγ φ * γ φ ^ multiDeg a‖ * ‖c a‖ := by
            rw [norm_mul (c a), mul_comm]
        _ ≤ (r_min ^ 2)⁻¹ * (2 * r) * ‖c a‖ :=
            mul_le_mul_of_nonneg_right hmid (norm_nonneg (c a))
    have hsumm_int : Summable fun a ↦
        ∫ φ, ‖c a * ((γ φ ^ 2)⁻¹ * dγ φ * γ φ ^ multiDeg a)‖ ∂μI := by
      refine (hsumm.mul_left ((r_min ^ 2)⁻¹ * (2 * r) * (μI Set.univ).toReal)).of_nonneg_of_le
        (fun a ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun a ↦ ?_
      refine (integral_mono_ae ((hterm_cont a).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self).norm (integrable_const _) (hbound_a a)).trans_eq ?_
      rw [integral_const, Measure.real_def, smul_eq_mul]; ring
    rw [integral_tsum
      (fun a ↦ (hterm_cont a).aestronglyMeasurable measurableSet_Icc |>.mono_set
        Set.Ioc_subset_Icc_self)
      (by
        have hlt : (∑' a, ENNReal.ofReal
            (∫ φ, ‖c a * ((γ φ ^ 2)⁻¹ * dγ φ * γ φ ^ multiDeg a)‖ ∂μI)) < ∞ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun a ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsumm_int]
          exact ENNReal.ofReal_lt_top
        refine ne_of_lt ((_root_.tsum_le_tsum fun a ↦ ?_).trans_lt hlt)
        rw [ofReal_integral_eq_lintegral_ofReal
          ((hterm_cont a).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).norm
          (.of_forall fun _ ↦ norm_nonneg _)]
        exact lintegral_mono fun φ ↦ by rw [ofReal_norm])]
    refine tsum_congr fun a ↦ ?_
    rw [integral_const_mul, intervalIntegral.integral_of_le hpi2_nn]
  have hγm_bd (φ : ℝ) (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
      r_min ≤ ‖γm φ‖ ∧ ‖γm φ‖ ≤ r ∧ ‖dγm φ‖ ≤ 2 * r := by
    rw [hγm_eq, norm_neg, hdγm_neg, norm_neg]
    exact hγp_bounds φ hφ
  have h1 := hswap γp dγp hγp_cont hdγp_cont hγp_bounds
  have h2 := hswap γm dγm (hγp_cont.neg.congr fun φ _ ↦ hγm_eq φ)
    (hdγp_cont.neg.congr fun φ _ ↦ hdγm_neg φ) hγm_bd
  rw [h1, h2]
  have hsumm_term (γ dγ : ℝ → ℂ)
      (hbd : ∀ φ ∈ Set.Icc 0 (Real.pi / 2), r_min ≤ ‖γ φ‖ ∧ ‖γ φ‖ ≤ r ∧ ‖dγ φ‖ ≤ 2 * r) :
      Summable fun a ↦
        c a * ∫ φ in (0 : ℝ)..(Real.pi / 2), (γ φ ^ 2)⁻¹ * dγ φ * γ φ ^ multiDeg a := by
    refine Summable.of_norm_bounded
      (hsumm.mul_left ((r_min ^ 2)⁻¹ * (2 * r) * (Real.pi / 2))) fun a ↦ ?_
    rw [norm_mul (c a), mul_comm ‖c a‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (c a))
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (r_min ^ 2)⁻¹ * (2 * r))
      fun φ hφ ↦ ?_).trans_eq (by rw [sub_zero, abs_of_nonneg hpi2_nn])
    rw [Set.uIoc_of_le hpi2_nn] at hφ
    have hφ_cc : φ ∈ Set.Icc 0 (Real.pi / 2) := ⟨hφ.1.le, hφ.2⟩
    obtain ⟨hge, hle, hdle⟩ := hbd φ hφ_cc
    have hinv_le : (‖γ φ‖ ^ 2)⁻¹ ≤ (r_min ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hr_min_pos) (pow_le_pow_left₀ hr_min_pos.le hge 2)
    have hpow_le : ‖γ φ‖ ^ multiDeg a ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (hle.trans hr.2.le)
    rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow]
    have hr2_nn : 0 ≤ (r_min ^ 2)⁻¹ * (2 * r) :=
      mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (by linarith [hr.1])
    calc (‖γ φ‖ ^ 2)⁻¹ * ‖dγ φ‖ * ‖γ φ‖ ^ multiDeg a
        ≤ (r_min ^ 2)⁻¹ * (2 * r) * 1 := by gcongr
      _ = (r_min ^ 2)⁻¹ * (2 * r) := mul_one _
  rw [← (hsumm_term γp dγp hγp_bounds).tsum_add (hsumm_term γm dγm hγm_bd)]
  have hmono (k : ℕ) :
      (∫ φ in (0 : ℝ)..(Real.pi / 2), (γp φ ^ 2)⁻¹ * dγp φ * γp φ ^ k) +
        (∫ φ in (0 : ℝ)..(Real.pi / 2), (γm φ ^ 2)⁻¹ * dγm φ * γm φ ^ k) =
      if k = 1 then -(2 * (Real.pi : ℂ) * Complex.I) else 0 := by
    have hscale (γ₀ dγ₀ : ℝ → ℂ) :
        ∫ φ in (0 : ℝ)..(Real.pi / 2),
          ((c_r * γ₀ φ) ^ 2)⁻¹ * (c_r * dγ₀ φ) * (c_r * γ₀ φ) ^ k =
        (c_r⁻¹ * c_r ^ k) *
          ∫ φ in (0 : ℝ)..(Real.pi / 2), (γ₀ φ ^ 2)⁻¹ * dγ₀ φ * γ₀ φ ^ k := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      have hinv : (c_r ^ 2)⁻¹ * c_r = c_r⁻¹ := by
        rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hc_r_ne, mul_one]
      rw [mul_pow, mul_pow, mul_inv]
      calc (c_r ^ 2)⁻¹ * (γ₀ φ ^ 2)⁻¹ * (c_r * dγ₀ φ) * (c_r ^ k * γ₀ φ ^ k)
          = ((c_r ^ 2)⁻¹ * c_r) * c_r ^ k * ((γ₀ φ ^ 2)⁻¹ * dγ₀ φ * γ₀ φ ^ k) := by ring
        _ = c_r⁻¹ * c_r ^ k * ((γ₀ φ ^ 2)⁻¹ * dγ₀ φ * γ₀ φ ^ k) := by rw [hinv]
    have hp_eq : ∫ φ in (0 : ℝ)..(Real.pi / 2), (γp φ ^ 2)⁻¹ * dγp φ * γp φ ^ k =
        (c_r⁻¹ * c_r ^ k) *
          ∫ φ in (0 : ℝ)..(Real.pi / 2), (γp0 φ ^ 2)⁻¹ * dγp0 φ * γp0 φ ^ k := by
      simpa only [hγp_scale, dγp] using hscale γp0 dγp0
    have hm_eq : ∫ φ in (0 : ℝ)..(Real.pi / 2), (γm φ ^ 2)⁻¹ * dγm φ * γm φ ^ k =
        (c_r⁻¹ * c_r ^ k) *
          ∫ φ in (0 : ℝ)..(Real.pi / 2), (γm0 φ ^ 2)⁻¹ * dγm0 φ * γm0 φ ^ k := by
      simpa only [hγm_scale, dγm] using hscale γm0 dγm0
    rw [hp_eq, hm_eq, ← mul_add, integral_pisierLensCurve_monomial hα k]
    split_ifs with hk
    · subst hk; rw [pow_one, inv_mul_cancel₀ hc_r_ne, one_mul]
    · rw [mul_zero]
  have hterm_eval (a : ι → ℕ) :
      c a * (∫ φ in (0 : ℝ)..(Real.pi / 2), (γp φ ^ 2)⁻¹ * dγp φ * γp φ ^ multiDeg a) +
        c a * (∫ φ in (0 : ℝ)..(Real.pi / 2), (γm φ ^ 2)⁻¹ * dγm φ * γm φ ^ multiDeg a) =
      if multiDeg a = 1 then -(2 * (Real.pi : ℂ) * Complex.I) * c a else 0 := by
    rw [← mul_add, hmono (multiDeg a)]
    split_ifs <;> ring
  simp_rw [hterm_eval]
  let emb : ι → (ι → ℕ) := fun idx ↦ Pi.single idx 1
  have hemb_inj : Function.Injective emb := fun idx₁ idx₂ h ↦ by
    by_contra hne
    have h1 := congrFun h idx₁
    simp [emb, Pi.single_eq_of_ne hne] at h1
  rw [tsum_eq_sum (s := Finset.univ.image emb)]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hdeg : multiDeg (emb idx) = 1 := (multiDeg_eq_one_iff _).2 ⟨idx, rfl⟩
    rw [ite_eq_left hdeg]
  · intro a ha
    have hnot : ¬ multiDeg a = 1 := by
      intro h1
      obtain ⟨idx, rfl⟩ := (multiDeg_eq_one_iff a).1 h1
      exact ha (Finset.mem_image_of_mem emb (Finset.mem_univ idx))
    rw [ite_eq_right hnot]

private def fiberIndLp {ι E : Type*} [Fintype ι]
    (G : SimpleFunc (EuclideanSpace ℝ ι) E) (A : E) :
    Lp ℂ 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
  (memLp_indicator_const 2 (G.measurableSet_fiber A).nullMeasurableSet (1 : ℂ)
    (Or.inr (measure_ne_top _ _))).toLp ((G ⁻¹' {A}).indicator fun _ ↦ (1 : ℂ))

private lemma coeFn_fiberIndLp {ι E : Type*} [Fintype ι]
    (G : SimpleFunc (EuclideanSpace ℝ ι) E) (A : E) :
    ⇑(fiberIndLp G A) =ᵐ[stdGaussian (EuclideanSpace ℝ ι)]
      (G ⁻¹' {A}).indicator fun _ ↦ (1 : ℂ) :=
  (memLp_indicator_const 2 (G.measurableSet_fiber A).nullMeasurableSet (1 : ℂ)
    (Or.inr (measure_ne_top _ _))).coeFn_toLp

private lemma hasFiniteRange_of_mem_range {α K : Type*} [MeasurableSpace α]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {G : SimpleFunc α (K →L[ℂ] K)}
    (hG_fin : ∀ g, (G g : K →ₗ[ℂ] K).HasFiniteRange) {A : K →L[ℂ] K} (hA : A ∈ G.range) :
    Module.Finite ℂ (LinearMap.range (A : K →ₗ[ℂ] K)) := by
  obtain ⟨g, rfl⟩ := SimpleFunc.mem_range.1 hA
  exact Module.Finite.iff_fg.2 (hG_fin g)

/-- Scalar complex Mehler extension of a simple function `G` on
`stdGaussian (EuclideanSpace ℝ ι)` with values in a complex normed space `E`. -/
def complexMehlerSimpleFunc {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : ℂ) (G : SimpleFunc (EuclideanSpace ℝ ι) E) :
    EuclideanSpace ℝ ι → E :=
  fun g ↦ ∑ A ∈ G.range, (complexMehlerL2 ι w (fiberIndLp G A) g) • A

/-- Definitional unfolding lemma for `PaperLib.complexMehlerSimpleFunc`. -/
theorem complexMehlerSimpleFunc_def {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : ℂ) (G : SimpleFunc (EuclideanSpace ℝ ι) E) (g : EuclideanSpace ℝ ι) :
    complexMehlerSimpleFunc w G g = ∑ A ∈ G.range,
      (complexMehlerL2 ι w
        ((memLp_indicator_const 2 (G.measurableSet_fiber A).nullMeasurableSet (1 : ℂ)
          (Or.inr (measure_ne_top _ _))).toLp
          ((G ⁻¹' {A}).indicator fun _ ↦ (1 : ℂ))) g) • A := by
  rfl

private lemma memLp_simpleFunc_stdGaussian_sm {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (f : SimpleFunc (EuclideanSpace ℝ ι) E) :
    MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
  (SimpleFunc.memLp_iff_finMeasSupp two_ne_zero ENNReal.ofNat_ne_top).2
    (SimpleFunc.finMeasSupp_iff_support.2
      (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top _ _)))

/-- Bochner–Schatten `L²(stdGaussian; S^b(K))` lift of `complexMehlerSimpleFunc w G` for a
finite-rank operator-valued simple function `G`. -/
theorem exists_schattenEnd_memLp_complexMehlerSimpleFunc {ι K : Type*} [Fintype ι]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : SimpleFunc (EuclideanSpace ℝ ι) (K →L[ℂ] K))
    (hG_fin : ∀ g, (G g : K →ₗ[ℂ] K).HasFiniteRange)
    (w : ℂ) (b : ℝ) (hb : 1 ≤ b) :
    ∃ H_b : EuclideanSpace ℝ ι → SchattenEnd ℂ K b hb,
      MemLp H_b 2 (stdGaussian (EuclideanSpace ℝ ι)) ∧
        ∀ g, (H_b g).toContinuousLinearMap = complexMehlerSimpleFunc w G g := by
  classical
  let Ω := EuclideanSpace ℝ ι
  let μ := stdGaussian Ω
  let carA (A : K →L[ℂ] K) : SchattenEnd ℂ K b hb :=
    if hA : A ∈ G.range then
      ⟨A, mem_schatten_of_finiteRank b hb (hasFiniteRange_of_mem_range hG_fin hA)⟩
    else 0
  let H_b : Ω → SchattenEnd ℂ K b hb := fun g ↦
    ∑ A ∈ G.range, (complexMehlerL2 ι w (fiberIndLp G A) g) • carA A
  have hH_mem : MemLp H_b 2 μ := by
    dsimp only [H_b]
    refine Finset.induction_on G.range ?_ fun A₀ s hA₀ ih ↦ ?_
    · simpa only [Finset.sum_empty, ← Pi.zero_def] using
        (MemLp.zero : MemLp (0 : Ω → SchattenEnd ℂ K b hb) 2 μ)
    · have h0 : MemLp (fun g : Ω ↦ complexMehlerL2 ι w (fiberIndLp G A₀) g • carA A₀) 2 μ :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (carA A₀)).comp_memLp'
          (Lp.memLp (complexMehlerL2 ι w (fiberIndLp G A₀)))
      have h1 := h0.add ih
      have h2 : (fun g ↦ ∑ A ∈ insert A₀ s, complexMehlerL2 ι w (fiberIndLp G A) g • carA A) =
          (fun g ↦ complexMehlerL2 ι w (fiberIndLp G A₀) g • carA A₀) +
            fun g ↦ ∑ A ∈ s, complexMehlerL2 ι w (fiberIndLp G A) g • carA A := by
        ext g; simp [Finset.sum_insert hA₀]
      rwa [h2]
  refine ⟨H_b, hH_mem, fun g ↦ ?_⟩
  dsimp only [H_b, complexMehlerSimpleFunc]
  rw [toCLM_sum_sm]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [OperatorGauge.Carrier.toContinuousLinearMap_smul]
  dsimp only [carA]; rw [dite_eq_left hA]

/-- Real Mehler `L²(stdGaussian; S^b(K))` contraction (`|r| ≤ 1`, `b ≥ 1`) for finite-rank
operator-valued simple functions. -/
theorem integral_sq_gauge_schatten_complexMehlerSimpleFunc_ofReal_le
    {ι K : Type*} [Fintype ι]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : SimpleFunc (EuclideanSpace ℝ ι) (K →L[ℂ] K))
    (hG_fin : ∀ g, (G g : K →ₗ[ℂ] K).HasFiniteRange)
    {r : ℝ} (hr : |r| ≤ 1) (b : ℝ) (hb : 1 ≤ b) :
    ∫ g, ((OperatorIdealFamily.schatten ℂ b hb).gauge
        (complexMehlerSimpleFunc (r : ℂ) G g)).toReal ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      ∫ g, ((OperatorIdealFamily.schatten ℂ b hb).gauge (G g)).toReal ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  let Ω := EuclideanSpace ℝ ι
  let μ := stdGaussian Ω
  let T_m : Ω × Ω → Ω := fun p ↦ r • p.1 + √(1 - r ^ 2) • p.2
  have hmp : MeasurePreserving T_m (μ.prod μ) μ :=
    ⟨by fun_prop, map_realMehler_stdGaussian hr⟩
  let G_car : SimpleFunc Ω (SchattenEnd ℂ K b hb) :=
    G.map fun A ↦ if hA : A ∈ G.range then
      ⟨A, mem_schatten_of_finiteRank b hb (hasFiniteRange_of_mem_range hG_fin hA)⟩ else 0
  have hG_car_toCLM (g : Ω) : (G_car g).toContinuousLinearMap = G g := by
    rw [SimpleFunc.map_apply, dite_eq_left (G.mem_range_self g)]
  have hG_car_memLp : MemLp G_car 2 μ := memLp_simpleFunc_stdGaussian_sm G_car
  obtain ⟨H_b, hH_mem, hH_clm⟩ :=
    exists_schattenEnd_memLp_complexMehlerSimpleFunc G hG_fin (r : ℂ) b hb
  obtain ⟨-, -, hreal_le⟩ := eLpNorm_realMehler_le hr hG_car_memLp
  have hA_ae : ∀ᵐ g ∂μ, ∀ A ∈ G.range,
      complexMehlerL2 ι (r : ℂ) (fiberIndLp G A) g =
        ∫ g', ((G ⁻¹' {A}).indicator (fun _ ↦ (1 : ℂ))) (T_m (g, g')) ∂μ := by
    rw [eventually_all_finset G.range]
    intro A _
    have hcomp_ae := hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_fiberIndLp G A)
    have hslice_ae : ∀ᵐ g ∂μ,
        (fun g' ↦ fiberIndLp G A (T_m (g, g'))) =ᵐ[μ]
          fun g' ↦ ((G ⁻¹' {A}).indicator (fun _ ↦ (1 : ℂ))) (T_m (g, g')) :=
      Measure.ae_ae_eq_curry_of_prod hcomp_ae
    filter_upwards [coeFn_complexMehlerL2_ofReal hr (fiberIndLp G A), hslice_ae] with g h1 h2
    exact h1.trans (integral_congr_ae h2)
  have hH_ae : H_b =ᵐ[μ] fun g ↦ ∫ g', G_car (T_m (g, g')) ∂μ := by
    have hGT_int : Integrable (G_car ∘ T_m) (μ.prod μ) :=
      (hG_car_memLp.comp_measurePreserving hmp).integrable one_le_two
    filter_upwards [hA_ae, hGT_int.prod_right_ae] with g hgA hg_int
    apply OperatorGauge.Carrier.toContinuousLinearMap_injective
    rw [hH_clm g]
    have hg_int' : Integrable (fun g' ↦ G_car (T_m (g, g'))) μ := hg_int
    have hclm_int := (OperatorGauge.Carrier.toContinuousLinearMapL
      ((OperatorIdealFamily.schatten ℂ b hb).operatorGauge K K)).integral_comp_comm hg_int'
    simp only [OperatorGauge.Carrier.toContinuousLinearMapL_apply] at hclm_int
    rw [← hclm_int]
    simp_rw [hG_car_toCLM]
    dsimp only [complexMehlerSimpleFunc]
    have hpt_G (g' : Ω) : G (T_m (g, g')) =
        ∑ A ∈ G.range,
          (((G ⁻¹' {A}).indicator (fun _ ↦ (1 : ℂ))) (T_m (g, g'))) • A := by
      rw [Finset.sum_eq_single (G (T_m (g, g')))]
      · rw [Set.indicator_of_mem rfl, one_smul]
      · intro A _ hne
        rw [Set.indicator_of_notMem (show T_m (g, g') ∉ G ⁻¹' {A} from fun h ↦ hne (Eq.symm h)),
          zero_smul]
      · intro hnot; exact absurd (G.mem_range_self _) hnot
    have hint_ind (A : K →L[ℂ] K) :
        Integrable (fun g' ↦
          (((G ⁻¹' {A}).indicator (fun _ ↦ (1 : ℂ))) (T_m (g, g'))) • A) μ := by
      have hm : Measurable fun g' : Ω ↦
          ((G ⁻¹' {A}).indicator (fun _ ↦ (1 : ℂ))) (T_m (g, g')) :=
        (measurable_const.indicator (G.measurableSet_fiber A)).comp
          (hmp.measurable.comp (measurable_const.prodMk measurable_id))
      exact ((integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun g' ↦ by
        by_cases h : T_m (g, g') ∈ G ⁻¹' {A} <;> simp [h])).smul_const A
    conv_rhs =>
      arg 2; ext g'; rw [hpt_G g']
    rw [integral_finsetSum _ fun A _ ↦ hint_ind A]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [hgA A hA, integral_smul_const]
  have heLp : eLpNorm H_b 2 μ ≤ eLpNorm G_car 2 μ :=
    (eLpNorm_congr_ae hH_ae).trans_le hreal_le
  rw [eLpNorm_two_eq_ofReal_sqrt_sm hH_mem, eLpNorm_two_eq_ofReal_sqrt_sm hG_car_memLp] at heLp
  have hsqrt_le := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 heLp
  have hsq_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq_le
  calc ∫ g, ((OperatorIdealFamily.schatten ℂ b hb).gauge
          (complexMehlerSimpleFunc (r : ℂ) G g)).toReal ^ 2 ∂μ
      = ∫ g, ‖H_b g‖ ^ 2 ∂μ := integral_congr_ae (.of_forall fun g ↦ by
          dsimp only; rw [← hH_clm g, ← SchattenSpace.norm_def])
    _ ≤ ∫ g, ‖G_car g‖ ^ 2 ∂μ := hsq_le
    _ = ∫ g, ((OperatorIdealFamily.schatten ℂ b hb).gauge (G g)).toReal ^ 2 ∂μ :=
        integral_congr_ae (.of_forall fun g ↦ by
          dsimp only; rw [SchattenSpace.norm_def, hG_car_toCLM g])

/-- Complex Mehler `L²(stdGaussian; S^2(K))` contraction (`‖w‖ ≤ 1`) for finite-rank
operator-valued simple functions. -/
theorem integral_sq_gauge_schatten_two_complexMehlerSimpleFunc_le
    {ι K : Type*} [Fintype ι]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : SimpleFunc (EuclideanSpace ℝ ι) (K →L[ℂ] K))
    (hG_fin : ∀ g, (G g : K →ₗ[ℂ] K).HasFiniteRange)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∫ g, ((OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
        (complexMehlerSimpleFunc w G g)).toReal ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      ∫ g, ((OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge (G g)).toReal ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  let Ω := EuclideanSpace ℝ ι
  let μ := stdGaussian Ω
  have hA_fin' (A : {A // A ∈ G.range}) : (A.1 : K →ₗ[ℂ] K).HasFiniteRange := by
    obtain ⟨g, hg⟩ := SimpleFunc.mem_range.1 A.2
    exact hg ▸ hG_fin g
  choose rA bA uA sA hbA huA _ hA_svd using
    fun A : {A // A ∈ G.range} ↦ exists_fin_svd_of_hasFiniteRange (hA_fin' A)
  let S_vec : Set K :=
    (⋃ A : {A // A ∈ G.range}, Set.range (bA A)) ∪ (⋃ A : {A // A ∈ G.range}, Set.range (uA A))
  have hS_fin : S_vec.Finite :=
    (Set.finite_iUnion fun A ↦ Set.finite_range (bA A)).union
      (Set.finite_iUnion fun A ↦ Set.finite_range (uA A))
  let W : Submodule ℂ K := Submodule.span ℂ S_vec
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ hS_fin
  let eW := stdOrthonormalBasis ℂ W
  let m := Module.finrank ℂ W
  let e : Fin m → K := fun i ↦ (eW i : K)
  have he : Orthonormal ℂ e := W.subtypeₗᵢ.orthonormal_comp_iff.2 eW.orthonormal
  obtain ⟨B, b_K, hB_sub, hb_coe⟩ := (show Orthonormal ℂ ((↑) : Set.range e → K) from
    ⟨by rintro ⟨_, i, rfl⟩; exact he.1 i,
     by rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ h; exact he.2 fun h' ↦ h (Subtype.ext (congrArg e h'))⟩
    ).exists_hilbertBasis_extension
  let emb : Fin m → B := fun i ↦ ⟨e i, hB_sub ⟨i, rfl⟩⟩
  have hb_emb (i : Fin m) : b_K (emb i) = e i := by rw [hb_coe]
  have hemb_inj : Function.Injective emb := fun i₁ i₂ h ↦ by
    have he_eq : e i₁ = e i₂ := congrArg (Subtype.val : B → K) h
    exact he.linearIndependent.injective he_eq
  have hW_mem_b (A : {A // A ∈ G.range}) (k : Fin (rA A)) : bA A k ∈ W :=
    Submodule.subset_span (Or.inl (Set.mem_iUnion.2 ⟨A, k, rfl⟩))
  have hW_mem_u (A : {A // A ∈ G.range}) (k : Fin (rA A)) : uA A k ∈ W :=
    Submodule.subset_span (Or.inr (Set.mem_iUnion.2 ⟨A, k, rfl⟩))
  have hA_off (A : {A // A ∈ G.range}) (β : B) (hβ : β ∉ Set.range emb) : A.1 (b_K β) = 0 := by
    rw [hA_svd A, sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [smul_apply, InnerProductSpace.rankOne_apply]
    have hbw : bA A k = ∑ i : Fin m, ⟪e i, bA A k⟫_ℂ • e i := by
      simpa [e, eW.repr_apply_apply] using
        congrArg Subtype.val (eW.sum_repr ⟨bA A k, hW_mem_b A k⟩).symm
    have horth : ⟪bA A k, b_K β⟫_ℂ = 0 := by
      rw [hbw, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_left, ← hb_emb i, b_K.orthonormal.2 (fun h ↦ hβ ⟨i, h⟩), mul_zero]
    rw [horth, zero_smul, smul_zero]
  have hA_in_W (A : {A // A ∈ G.range}) (v : K) : A.1 v ∈ W := by
    rw [hA_svd A, sum_apply]
    refine Submodule.sum_mem W fun k _ ↦ ?_
    rw [smul_apply, InnerProductSpace.rankOne_apply]
    exact Submodule.smul_mem W _ (Submodule.smul_mem W _ (hW_mem_u A k))
  have hgauge_sq_fin {X : K →L[ℂ] K}
      (hoff : ∀ β ∉ Set.range emb, X (b_K β) = 0) (hinW : ∀ v, X v ∈ W) :
      ((OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge X).toReal ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, ‖⟪e j, X (e i)⟫_ℂ‖ ^ 2 := by
    have hhs : (OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge X =
        (OperatorIdealFamily.hilbertSchmidt ℂ).gauge X :=
      congrArg (fun Φ : OperatorIdealFamily ℂ ↦ Φ.gauge X) OperatorIdealFamily.schatten_two
    rw [hhs, OperatorIdealFamily.gauge_hilbertSchmidt X b_K,
      ContinuousLinearMap.hilbertSchmidtEnergy_def,
      tsum_eq_sum (s := Finset.univ.image emb) fun β hβ ↦ by
        rw [hoff β fun ⟨i, hi⟩ ↦ hβ (hi ▸ Finset.mem_image_of_mem emb (Finset.mem_univ i)),
          eNorm_zero, zero_pow two_ne_zero],
      Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
    have henn : (∑ i : Fin m, ‖X (b_K (emb i))‖ₑ ^ 2) =
        ENNReal.ofReal (∑ i : Fin m, ∑ j : Fin m, ‖⟪e j, X (e i)⟫_ℂ‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hb_emb i, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      congr 1
      have hw_parseval := eW.sum_sq_norm_inner_right ⟨X (e i), hinW (e i)⟩
      simpa [e] using hw_parseval.symm
    rw [henn, ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity),
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _),
      ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hG_sq (g : Ω) :
      ((OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge (G g)).toReal ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, ‖⟪e j, G g (e i)⟫_ℂ‖ ^ 2 :=
    hgauge_sq_fin (fun β hβ ↦ hA_off ⟨G g, G.mem_range_self g⟩ β hβ)
      (fun v ↦ hA_in_W ⟨G g, G.mem_range_self g⟩ v)
  have hM_sq (g : Ω) :
      ((OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
          (complexMehlerSimpleFunc w G g)).toReal ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, ‖⟪e j, complexMehlerSimpleFunc w G g (e i)⟫_ℂ‖ ^ 2 := by
    refine hgauge_sq_fin (fun β hβ ↦ ?_) (fun v ↦ ?_)
    · dsimp only [complexMehlerSimpleFunc]; rw [sum_apply, ← Finset.sum_attach]
      exact Finset.sum_eq_zero fun A _ ↦ by rw [smul_apply, hA_off A β hβ, smul_zero]
    · dsimp only [complexMehlerSimpleFunc]; rw [sum_apply, ← Finset.sum_attach]
      exact Submodule.sum_mem W fun A _ ↦ Submodule.smul_mem W _ (hA_in_W A v)
  simp_rw [hM_sq, hG_sq]
  have hij_le (i j : Fin m) :
      Integrable (fun g ↦ ‖⟪e j, complexMehlerSimpleFunc w G g (e i)⟫_ℂ‖ ^ 2) μ ∧
      Integrable (fun g ↦ ‖⟪e j, G g (e i)⟫_ℂ‖ ^ 2) μ ∧
      (∫ g, ‖⟪e j, complexMehlerSimpleFunc w G g (e i)⟫_ℂ‖ ^ 2 ∂μ ≤
        ∫ g, ‖⟪e j, G g (e i)⟫_ℂ‖ ^ 2 ∂μ) := by
    let f_ij : Lp ℂ 2 μ :=
      (memLp_simpleFunc_stdGaussian_sm (G.map fun A ↦ ⟪e j, A (e i)⟫_ℂ)).toLp
        (G.map fun A ↦ ⟪e j, A (e i)⟫_ℂ)
    have hf_ij_eq : f_ij = ∑ A ∈ G.range, ⟪e j, A (e i)⟫_ℂ • fiberIndLp G A := by
      apply Lp.ext_iff.2
      have hsum_ae : ⇑(∑ A ∈ G.range, ⟪e j, A (e i)⟫_ℂ • fiberIndLp G A) =ᵐ[μ]
          fun g ↦ ∑ A ∈ G.range, ⟪e j, A (e i)⟫_ℂ * (fiberIndLp G A) g := by
        induction G.range using Finset.induction_on with
        | empty => filter_upwards [Lp.coeFn_zero ℂ 2 μ] with g hg; rw [Finset.sum_empty, hg]; simp
        | @insert A₀ s hA₀ ih =>
          rw [Finset.sum_insert hA₀]
          filter_upwards [Lp.coeFn_add (⟪e j, A₀ (e i)⟫_ℂ • fiberIndLp G A₀)
              (∑ A ∈ s, ⟪e j, A (e i)⟫_ℂ • fiberIndLp G A),
            Lp.coeFn_smul ⟪e j, A₀ (e i)⟫_ℂ (fiberIndLp G A₀), ih] with g hadd hsmul hih
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih, Finset.sum_insert hA₀]
      refine ((memLp_simpleFunc_stdGaussian_sm _).coeFn_toLp).trans
        (EventuallyEq.trans ?_ hsum_ae.symm)
      filter_upwards [(eventually_all_finset G.range).2 fun A _ ↦ coeFn_fiberIndLp G A] with g hg
      rw [SimpleFunc.map_apply, Finset.sum_eq_single (G g)]
      · rw [hg (G g) (G.mem_range_self g), Set.indicator_of_mem rfl, mul_one]
      · intro A hA hne
        rw [hg A hA, Set.indicator_of_notMem (show g ∉ G ⁻¹' {A} from fun h ↦ hne (Eq.symm h)),
          mul_zero]
      · intro hnot; exact absurd (G.mem_range_self g) hnot
    have hM_ae : ⇑(complexMehlerL2 ι w f_ij) =ᵐ[μ]
        fun g ↦ ⟪e j, complexMehlerSimpleFunc w G g (e i)⟫_ℂ := by
      rw [hf_ij_eq, map_sum]
      have hsum_ae : ⇑(∑ A ∈ G.range, complexMehlerL2 ι w (⟪e j, A (e i)⟫_ℂ • fiberIndLp G A)) =ᵐ[μ]
          fun g ↦ ∑ A ∈ G.range, ⟪e j, A (e i)⟫_ℂ * complexMehlerL2 ι w (fiberIndLp G A) g := by
        induction G.range using Finset.induction_on with
        | empty => filter_upwards [Lp.coeFn_zero ℂ 2 μ] with g hg; rw [Finset.sum_empty, hg]; simp
        | @insert A₀ s hA₀ ih =>
          rw [Finset.sum_insert hA₀, map_smul]
          filter_upwards [Lp.coeFn_add (⟪e j, A₀ (e i)⟫_ℂ • complexMehlerL2 ι w (fiberIndLp G A₀))
              (∑ A ∈ s, complexMehlerL2 ι w (⟪e j, A (e i)⟫_ℂ • fiberIndLp G A)),
            Lp.coeFn_smul ⟪e j, A₀ (e i)⟫_ℂ (complexMehlerL2 ι w (fiberIndLp G A₀)), ih]
            with g hadd hsmul hih
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih, Finset.sum_insert hA₀]
      filter_upwards [hsum_ae] with g hg
      rw [hg]; dsimp only [complexMehlerSimpleFunc]
      rw [sum_apply, inner_sum]
      exact Finset.sum_congr rfl fun A _ ↦ by rw [smul_apply, inner_smul_right, mul_comm]
    have hG_ae : ⇑f_ij =ᵐ[μ] fun g ↦ ⟪e j, G g (e i)⟫_ℂ := by
      filter_upwards [(memLp_simpleFunc_stdGaussian_sm
        (G.map fun A ↦ ⟪e j, A (e i)⟫_ℂ)).coeFn_toLp] with g hg
      rw [hg, SimpleFunc.map_apply]
    have hint1 : Integrable (fun g ↦ ‖⟪e j, complexMehlerSimpleFunc w G g (e i)⟫_ℂ‖ ^ 2) μ :=
      ((Lp.memLp (complexMehlerL2 ι w f_ij)).integrable_norm_pow two_ne_zero).congr
        (hM_ae.mono fun g hg ↦ by dsimp only at hg ⊢; rw [hg])
    have hint2 : Integrable (fun g ↦ ‖⟪e j, G g (e i)⟫_ℂ‖ ^ 2) μ :=
      ((Lp.memLp f_ij).integrable_norm_pow two_ne_zero).congr
        (hG_ae.mono fun g hg ↦ by dsimp only at hg ⊢; rw [hg])
    have hnorm_le : ‖complexMehlerL2 ι w f_ij‖ ≤ ‖f_ij‖ :=
      ((complexMehlerL2 ι w).le_opNorm f_ij).trans
        (mul_le_of_le_one_left (norm_nonneg f_ij) (norm_complexMehlerL2_le hw))
    have heLp_le : eLpNorm (complexMehlerL2 ι w f_ij) 2 μ ≤ eLpNorm f_ij 2 μ := by
      rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hnorm_le
    rw [eLpNorm_two_eq_ofReal_sqrt_sm (Lp.memLp _),
      eLpNorm_two_eq_ofReal_sqrt_sm (Lp.memLp _)] at heLp_le
    have hsqrt_le := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 heLp_le
    have hsq_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq_le
    refine ⟨hint1, hint2, ?_⟩
    calc ∫ g, ‖⟪e j, complexMehlerSimpleFunc w G g (e i)⟫_ℂ‖ ^ 2 ∂μ
        = ∫ g, ‖complexMehlerL2 ι w f_ij g‖ ^ 2 ∂μ :=
          integral_congr_ae (hM_ae.symm.mono fun g hg ↦ by dsimp only at hg ⊢; rw [hg])
      _ ≤ ∫ g, ‖f_ij g‖ ^ 2 ∂μ := hsq_le
      _ = ∫ g, ‖⟪e j, G g (e i)⟫_ℂ‖ ^ 2 ∂μ :=
          integral_congr_ae (hG_ae.mono fun g hg ↦ by dsimp only at hg ⊢; rw [hg])
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hij_le i j).1,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hij_le i j).2.1]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hij_le i j).1,
    integral_finsetSum _ fun j _ ↦ (hij_le i j).2.1]
  exact Finset.sum_le_sum fun j _ ↦ (hij_le i j).2.2

private lemma norm_integral_operatorTrace_symm_sm {α K : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 1 / p + 1 / q = 1)
    {Y : α → SchattenEnd ℂ K p hp} {F : α → SchattenEnd ℂ K q hq}
    (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) :
    ‖∫ g, ((adjoint (Y g).toContinuousLinearMap).comp
        (F g).toContinuousLinearMap).operatorTrace ∂μ‖ =
      ‖∫ g, ((adjoint (F g).toContinuousLinearMap).comp
        (Y g).toContinuousLinearMap).operatorTrace ∂μ‖ := by
  have hInt := (integrable_and_norm_integral_operatorTrace_le_L2 hp hq hpq hF hY).1
  have hconj := (Complex.conjCLE.toContinuousLinearMap).integral_comp_comm hInt
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hconj
  have hpt (g : α) :
      conj (((adjoint (F g).toContinuousLinearMap).comp
          (Y g).toContinuousLinearMap).operatorTrace) =
        ((adjoint (Y g).toContinuousLinearMap).comp
          (F g).toContinuousLinearMap).operatorTrace := by
    rw [← Complex.star_def, ← ContinuousLinearMap.operatorTrace_adjoint, adjoint_comp,
      adjoint_adjoint]
  simp_rw [hpt] at hconj
  rw [hconj, Complex.norm_conj]

/-- Mapping a simple function `G` through `ψ : E → F` commutes a.e. with
`complexMehlerSimpleFunc`. -/
private lemma complexMehlerSimpleFunc_map {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (w : ℂ) (G : SimpleFunc (EuclideanSpace ℝ ι) E) (ψ : E → F) :
    complexMehlerSimpleFunc w (G.map ψ) =ᵐ[stdGaussian (EuclideanSpace ℝ ι)]
      fun g ↦ ∑ A ∈ G.range, (complexMehlerL2 ι w (fiberIndLp G A) g) • ψ A := by
  classical
  let Ω := EuclideanSpace ℝ ι
  let μ := stdGaussian Ω
  have hsum_coe (s : Finset E) (f : E → Lp ℂ 2 μ) :
      ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun g ↦ ∑ i ∈ s, f i g := by
    induction s using Finset.induction_on with
    | empty => filter_upwards [Lp.coeFn_zero ℂ 2 μ] with g hg; rw [Finset.sum_empty, hg]; rfl
    | @insert i₀ t hi₀ ih =>
      rw [Finset.sum_insert hi₀]
      filter_upwards [Lp.coeFn_add (f i₀) (∑ i ∈ t, f i), ih] with g hadd hih
      rw [hadd, Pi.add_apply, hih, Finset.sum_insert hi₀]
  have hindM_eq (X : F) :
      fiberIndLp (G.map ψ) X = ∑ A ∈ G.range.filter (fun A ↦ ψ A = X), fiberIndLp G A := by
    apply Lp.ext_iff.2
    refine (coeFn_fiberIndLp (G.map ψ) X).trans (EventuallyEq.trans ?_ (hsum_coe _ _).symm)
    filter_upwards [(eventually_all_finset G.range).2 fun A _ ↦ coeFn_fiberIndLp G A] with g hg
    by_cases hX : ψ (G g) = X
    · rw [Set.indicator_of_mem (show (G.map ψ) g = X from hX), Finset.sum_eq_single (G g)]
      · rw [hg _ (G.mem_range_self g), Set.indicator_of_mem rfl]
      · intro A hAf hne
        rw [hg A (Finset.mem_filter.1 hAf).1,
          Set.indicator_of_notMem (show g ∉ G ⁻¹' {A} from fun h ↦ hne h.symm)]
      · intro hnot; exact absurd (Finset.mem_filter.2 ⟨G.mem_range_self g, hX⟩) hnot
    · rw [Set.indicator_of_notMem (show (G.map ψ) g ≠ X from hX)]
      symm; refine Finset.sum_eq_zero fun A hAf ↦ ?_
      rw [hg A (Finset.mem_filter.1 hAf).1]
      exact Set.indicator_of_notMem (show g ∉ G ⁻¹' {A} from fun h ↦
        hX (by have heq : G g = A := h; rw [heq, (Finset.mem_filter.1 hAf).2])) _
  have hX_ae (X : F) :
      ∀ᵐ g ∂μ, (complexMehlerL2 ι w (fiberIndLp (G.map ψ) X) g) • X =
        ∑ A ∈ G.range.filter (fun A ↦ ψ A = X),
          (complexMehlerL2 ι w (fiberIndLp G A) g) • ψ A := by
    rw [hindM_eq X, map_sum]
    filter_upwards [hsum_coe _ fun A ↦ complexMehlerL2 ι w (fiberIndLp G A)] with g hg
    rw [hg, Finset.sum_smul]
    exact Finset.sum_congr rfl fun A hAf ↦ by rw [(Finset.mem_filter.1 hAf).2]
  filter_upwards [(eventually_all_finset (G.map ψ).range).2 fun X _ ↦ hX_ae X] with g hgX
  dsimp only [complexMehlerSimpleFunc]
  refine (Finset.sum_congr rfl hgX).trans ?_
  exact Finset.sum_fiberwise_of_maps_to
    (fun A hA ↦ by obtain ⟨g₀, rfl⟩ := SimpleFunc.mem_range.1 hA; exact (G.map ψ).mem_range_self g₀)
    _

/-- Hadamard three-lines contraction of `complexMehlerSimpleFunc` in
`L²(stdGaussian (EuclideanSpace ℝ ι); S^p(K))` along Pisier's lens curves
`pisierLensCurve ε (π θ / 2) φ` (`|ε| ≤ 1 / 2`, `φ ∈ [0, π / 2]`). -/
theorem L2_complexMehlerSimpleFunc_lens_le {ι K : Type*} [Fintype ι]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {p p₀ θ ε φ : ℝ} (hp : 1 < p) (hp₀ : 1 < p₀) (hθ : θ ∈ Set.Ioo 0 1)
    (hp_θ : 1 / p = (1 - θ) / p₀ + θ / 2) (hε : |ε| ≤ 1 / 2)
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2))
    (G : SimpleFunc (EuclideanSpace ℝ ι) (K →L[ℂ] K))
    (hG_fin : ∀ g, (G g : K →ₗ[ℂ] K).HasFiniteRange) :
    ∫ g, ((OperatorIdealFamily.schatten ℂ p hp.le).gauge
        (complexMehlerSimpleFunc (pisierLensCurve ε (Real.pi * θ / 2) φ) G g)).toReal ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      ∫ g, ((OperatorIdealFamily.schatten ℂ p hp.le).gauge (G g)).toReal ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  let Ω := EuclideanSpace ℝ ι
  let μ := stdGaussian Ω
  let α : ℝ := Real.pi * θ / 2
  rcases eq_or_lt_of_le hφ.1 with rfl | hφ_pos
  · rw [(pisierLensCurve_endpoints ε α).1]
    exact integral_sq_gauge_schatten_complexMehlerSimpleFunc_ofReal_le G hG_fin
      (hε.trans (by norm_num)) p hp.le
  rcases eq_or_lt_of_le hφ.2 with rfl | hφ_lt
  · rw [(pisierLensCurve_endpoints ε α).2, ← Complex.ofReal_neg]
    exact integral_sq_gauge_schatten_complexMehlerSimpleFunc_ofReal_le G hG_fin
      ((abs_neg ε).trans_le (hε.trans (by norm_num))) p hp.le
  let b : ℝ := -(2 / Real.pi) * Real.log (Real.tan φ)
  rw [pisierLensCurve_eq_pisierMobius ⟨hθ.1.le, hθ.2.le⟩ ⟨hφ_pos, hφ_lt⟩]
  obtain ⟨H_p, hH_mem, hH_clm⟩ :=
    exists_schattenEnd_memLp_complexMehlerSimpleFunc G hG_fin (pisierMobius ε b (θ : ℂ)) p hp.le
  set L_G : ℝ := √(∫ g, ((OperatorIdealFamily.schatten ℂ p hp.le).gauge (G g)).toReal ^ 2 ∂μ)
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := .conjExponent hp
  have hq : 1 ≤ q := hpq.symm.lt.le
  have hpq_inv : 1 / p + 1 / q = 1 := holderConjugate_inv_sum_sm hpq
  set q₀ : ℝ := p₀ / (p₀ - 1)
  have hp₀q₀ : p₀.HolderConjugate q₀ := .conjExponent hp₀
  have hq₀ : 1 ≤ q₀ := hp₀q₀.symm.lt.le
  have hp₀q₀_inv : 1 / p₀ + 1 / q₀ = 1 := holderConjugate_inv_sum_sm hp₀q₀
  have hq_θ : 1 / q = (1 - θ) / q₀ + θ / 2 := by
    have h2 : ((1 - θ) / p₀ + θ / 2) + ((1 - θ) / q₀ + θ / 2) = 1 := by
      calc ((1 - θ) / p₀ + θ / 2) + ((1 - θ) / q₀ + θ / 2)
          = (1 - θ) * (1 / p₀ + 1 / q₀) + θ := by ring
        _ = 1 := by rw [hp₀q₀_inv]; ring
    linarith [hp_θ, hpq_inv, h2]
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hsqrt_le : √(∫ g, ‖H_p g‖ ^ 2 ∂μ) ≤ L_G := by
    refine norm_L2_schatten_le_of_trace_pairing (hpq := hpq.symm) hH_mem (Real.sqrt_nonneg _)
      fun F ↦ ?_
    set L_F : ℝ := √(∫ g, ((OperatorIdealFamily.schatten ℂ q hq).gauge (F.1 g)).toReal ^ 2 ∂μ)
    let S_G : Finset (K →L[ℂ] K) := G.range.filter (· ≠ 0)
    let S_F : Finset (K →L[ℂ] K) := F.1.range.filter (· ≠ 0)
    have hA_props (A : {A // A ∈ S_G}) :
        (A.1 : K →ₗ[ℂ] K).HasFiniteRange ∧
        0 < ((OperatorIdealFamily.schatten ℂ p hp.le).gauge A.1).toReal ∧
        (OperatorIdealFamily.schatten ℂ p hp.le).gauge A.1 < ∞ := by
      obtain ⟨g₀, hg₀⟩ := SimpleFunc.mem_range.1 (Finset.mem_filter.1 A.2).1
      have hfr : (A.1 : K →ₗ[ℂ] K).HasFiniteRange := hg₀ ▸ hG_fin g₀
      have hfin : (OperatorIdealFamily.schatten ℂ p hp.le).gauge A.1 < ∞ := by
        simpa [OperatorIdealFamily.operatorGauge_apply] using OperatorGauge.mem_finiteSubmodule.1
          (mem_schatten_of_finiteRank p hp.le (Module.Finite.iff_fg.2 hfr))
      exact ⟨hfr, ENNReal.toReal_pos ((eNorm_pos.2 (Finset.mem_filter.1 A.2).2).trans_le
        ((OperatorIdealFamily.schatten ℂ p hp.le).enorm_le_gauge A.1)).ne' hfin.ne, hfin⟩
    have hB_props (B : {B // B ∈ S_F}) :
        (B.1 : K →ₗ[ℂ] K).HasFiniteRange ∧
        0 < ((OperatorIdealFamily.schatten ℂ q hq).gauge B.1).toReal ∧
        (OperatorIdealFamily.schatten ℂ q hq).gauge B.1 < ∞ := by
      obtain ⟨g₀, hg₀⟩ := SimpleFunc.mem_range.1 (Finset.mem_filter.1 B.2).1
      have hfr : (B.1 : K →ₗ[ℂ] K).HasFiniteRange :=
        hg₀ ▸ ((mem_finiteRankSimpleFuncs_iff μ).1 F.2).2 g₀
      have hfin : (OperatorIdealFamily.schatten ℂ q hq).gauge B.1 < ∞ := by
        simpa [OperatorIdealFamily.operatorGauge_apply] using OperatorGauge.mem_finiteSubmodule.1
          (mem_schatten_of_finiteRank q hq (Module.Finite.iff_fg.2 hfr))
      exact ⟨hfr, ENNReal.toReal_pos ((eNorm_pos.2 (Finset.mem_filter.1 B.2).2).trans_le
        ((OperatorIdealFamily.schatten ℂ q hq).enorm_le_gauge B.1)).ne' hfin.ne, hfin⟩
    choose rA bA uA sA hbA huA hsA hA_svd using
      fun A : {A // A ∈ S_G} ↦ exists_fin_svd_of_hasFiniteRange (hA_props A).1
    choose rB bB uB sB hbB huB hsB hB_svd using
      fun B : {B // B ∈ S_F} ↦ exists_fin_svd_of_hasFiniteRange (hB_props B).1
    let nA (A : {A // A ∈ S_G}) : ℝ := ((OperatorIdealFamily.schatten ℂ p hp.le).gauge A.1).toReal
    let nB (B : {B // B ∈ S_F}) : ℝ := ((OperatorIdealFamily.schatten ℂ q hq).gauge B.1).toReal
    let opG (z : ℂ) (A : K →L[ℂ] K) : K →L[ℂ] K :=
      if hA : A ∈ S_G then
        (nA ⟨A, hA⟩ : ℂ) • svdAnalyticFamily (bA ⟨A, hA⟩) (uA ⟨A, hA⟩)
          (fun k ↦ sA ⟨A, hA⟩ k / nA ⟨A, hA⟩) p₀ 2 p z
      else 0
    let opF_adj (z : ℂ) (B : K →L[ℂ] K) : K →L[ℂ] K :=
      if hB : B ∈ S_F then
        (nB ⟨B, hB⟩ : ℂ) • svdAnalyticFamily (uB ⟨B, hB⟩) (bB ⟨B, hB⟩)
          (fun l ↦ sB ⟨B, hB⟩ l / nB ⟨B, hB⟩) q₀ 2 q z
      else 0
    let Gz (z : ℂ) : SimpleFunc Ω (K →L[ℂ] K) := G.map (opG z)
    let Fz (z : ℂ) : SimpleFunc Ω (K →L[ℂ] K) := F.1.map (fun B ↦ adjoint (opF_adj z B))
    have hsvd_fin {r : ℕ} (bv uv : Fin r → K) (sv : Fin r → ℝ) (a₀ a₁ a : ℝ) (z : ℂ) :
        (svdAnalyticFamily bv uv sv a₀ a₁ a z : K →ₗ[ℂ] K).HasFiniteRange := by
      rw [svdAnalyticFamily_def]
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp
      | @insert k sk hk ih =>
        rw [Finset.sum_insert hk]; exact ((hasFiniteRange_rankOne (uv k) (bv k)).smul _).add ih
    have hadj_rankOne (x y : K) :
        adjoint (InnerProductSpace.rankOne ℂ x y) = InnerProductSpace.rankOne ℂ y x := by
      ext v; apply ext_inner_right ℂ; intro w
      rw [adjoint_inner_left, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
        inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    have hGz_fin (z : ℂ) (g : Ω) : (Gz z g : K →ₗ[ℂ] K).HasFiniteRange := by
      dsimp only [Gz, SimpleFunc.map_apply, opG]; split_ifs with hA
      · exact (hsvd_fin _ _ _ _ _ _ _).smul _
      · simp
    have hFz_fin (z : ℂ) (g : Ω) : (Fz z g : K →ₗ[ℂ] K).HasFiniteRange := by
      dsimp only [Fz, SimpleFunc.map_apply, opF_adj]; split_ifs with hB
      · rw [svdAnalyticFamily_def, map_smulₛₗ, map_sum]
        refine LinearMap.HasFiniteRange.smul ?_ _
        induction (Finset.univ : Finset (Fin (rB ⟨F.1 g, hB⟩))) using Finset.induction_on with
        | empty => simp
        | @insert l sl hl ih =>
          rw [Finset.sum_insert hl, map_smulₛₗ, hadj_rankOne]
          exact ((hasFiniteRange_rankOne _ _).smul _).add ih
      · simp
    have hopG_theta (A : K →L[ℂ] K) (hA : A ∈ G.range) : opG (θ : ℂ) A = A := by
      dsimp only [opG]; by_cases h0 : A = 0
      · subst h0; simp [S_G]
      · have hS : A ∈ S_G := Finset.mem_filter.2 ⟨hA, h0⟩
        have hsvd : A = ∑ k, (sA ⟨A, hS⟩ k : ℂ) •
            InnerProductSpace.rankOne ℂ (uA ⟨A, hS⟩ k) (bA ⟨A, hS⟩ k) := hA_svd ⟨A, hS⟩
        rw [dite_eq_left hS, svdAnalyticFamily_at_theta _ _
          (fun k ↦ div_pos (hsA ⟨A, hS⟩ k) (hA_props ⟨A, hS⟩).2.1) hp_pos hp_θ, Finset.smul_sum]
        conv_rhs => rw [hsvd]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [smul_smul, ← Complex.ofReal_mul, mul_div_cancel₀ _ (hA_props ⟨A, hS⟩).2.1.ne']
    have hopF_theta (B : K →L[ℂ] K) (hB : B ∈ F.1.range) : adjoint (opF_adj (θ : ℂ) B) = B := by
      dsimp only [opF_adj]; by_cases h0 : B = 0
      · subst h0; simp [S_F]
      · have hS : B ∈ S_F := Finset.mem_filter.2 ⟨hB, h0⟩
        have hsvd : B = ∑ l, (sB ⟨B, hS⟩ l : ℂ) •
            InnerProductSpace.rankOne ℂ (uB ⟨B, hS⟩ l) (bB ⟨B, hS⟩ l) := hB_svd ⟨B, hS⟩
        rw [dite_eq_left hS, svdAnalyticFamily_at_theta _ _
          (fun l ↦ div_pos (hsB ⟨B, hS⟩ l) (hB_props ⟨B, hS⟩).2.1) hq_pos hq_θ, Finset.smul_sum]
        have hsum_adj : ∑ l : Fin (rB ⟨B, hS⟩), (nB ⟨B, hS⟩ : ℂ) •
            (((sB ⟨B, hS⟩ l / nB ⟨B, hS⟩ : ℝ) : ℂ) •
              InnerProductSpace.rankOne ℂ (bB ⟨B, hS⟩ l) (uB ⟨B, hS⟩ l)) = adjoint B := by
          conv_rhs => rw [hsvd, map_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [smul_smul, ← Complex.ofReal_mul, mul_div_cancel₀ _ (hB_props ⟨B, hS⟩).2.1.ne',
              map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, hadj_rankOne]
        rw [hsum_adj, adjoint_adjoint]
    have hgauge_unit {r : ℕ} {bv uv : Fin r → K} {sv : Fin r → ℝ} {a : ℝ} (ha : 1 ≤ a)
        {X : K →L[ℂ] K} (hX : X = ∑ k, (sv k : ℂ) • InnerProductSpace.rankOne ℂ (uv k) (bv k))
        (hpos : 0 < ((OperatorIdealFamily.schatten ℂ a ha).gauge X).toReal)
        (hfin : (OperatorIdealFamily.schatten ℂ a ha).gauge X < ∞) :
        (OperatorIdealFamily.schatten ℂ a ha).gauge
          (∑ k, ((sv k / ((OperatorIdealFamily.schatten ℂ a ha).gauge X).toReal : ℝ) : ℂ) •
            InnerProductSpace.rankOne ℂ (uv k) (bv k)) = 1 := by
      set nX := ((OperatorIdealFamily.schatten ℂ a ha).gauge X).toReal
      have heq : (∑ k, ((sv k / nX : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (uv k) (bv k)) =
          ((nX⁻¹ : ℝ) : ℂ) • X := by
        rw [hX, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, ← Complex.ofReal_mul, inv_mul_eq_div]
      rw [heq, (OperatorIdealFamily.schatten ℂ a ha).gauge_smul, ← ofReal_norm,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
        ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.inv_mul_cancel
        (pos_iff_ne_zero.1 (by
          rw [← ENNReal.ofReal_toReal hfin.ne]; exact ENNReal.ofReal_pos.2 hpos)) hfin.ne
    have hB_adj_svd (B : {B // B ∈ S_F}) :
        adjoint B.1 = ∑ l, (sB B l : ℂ) • InnerProductSpace.rankOne ℂ (bB B l) (uB B l) := by
      conv_lhs => rw [hB_svd B, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, hadj_rankOne]
    have hGz_edge (z : ℂ) (a_e : ℝ) (ha_e : 1 ≤ a_e)
        (hedge : ∀ A : {A // A ∈ S_G},
          (OperatorIdealFamily.schatten ℂ a_e ha_e).gauge
            (svdAnalyticFamily (bA A) (uA A) (fun k ↦ sA A k / nA A) p₀ 2 p z) = 1) :
        ∫ g, ((OperatorIdealFamily.schatten ℂ a_e ha_e).gauge (Gz z g)).toReal ^ 2 ∂μ =
          L_G ^ 2 := by
      rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      dsimp only [Gz, SimpleFunc.map_apply, opG]; by_cases h0 : G g = 0
      · have hnot : G g ∉ S_G := by simp [S_G, h0]
        rw [dite_eq_right hnot, h0, (OperatorIdealFamily.schatten ℂ a_e ha_e).gauge_zero,
          (OperatorIdealFamily.schatten ℂ p hp.le).gauge_zero]
      · have hS : G g ∈ S_G := Finset.mem_filter.2 ⟨G.mem_range_self g, h0⟩
        rw [dite_eq_left hS, (OperatorIdealFamily.schatten ℂ a_e ha_e).gauge_smul,
          hedge ⟨G g, hS⟩, mul_one, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (hA_props ⟨G g, hS⟩).2.1.le,
          ENNReal.toReal_ofReal (hA_props ⟨G g, hS⟩).2.1.le]
    have hFz_edge (z : ℂ) (b_e : ℝ) (hb_e : 1 ≤ b_e)
        (hedge : ∀ B : {B // B ∈ S_F},
          (OperatorIdealFamily.schatten ℂ b_e hb_e).gauge
            (svdAnalyticFamily (uB B) (bB B) (fun l ↦ sB B l / nB B) q₀ 2 q z) = 1) :
        ∫ g, ((OperatorIdealFamily.schatten ℂ b_e hb_e).gauge (Fz z g)).toReal ^ 2 ∂μ =
          L_F ^ 2 := by
      rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      dsimp only [Fz, SimpleFunc.map_apply, opF_adj]; by_cases h0 : F.1 g = 0
      · have hnot : F.1 g ∉ S_F := by simp [S_F, h0]
        rw [dite_eq_right hnot, h0, map_zero, (OperatorIdealFamily.schatten ℂ b_e hb_e).gauge_zero,
          (OperatorIdealFamily.schatten ℂ q hq).gauge_zero]
      · have hS : F.1 g ∈ S_F := Finset.mem_filter.2 ⟨F.1.mem_range_self g, h0⟩
        rw [dite_eq_left hS, gauge_schatten_adjoint,
          (OperatorIdealFamily.schatten ℂ b_e hb_e).gauge_smul,
          hedge ⟨F.1 g, hS⟩, mul_one, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (hB_props ⟨F.1 g, hS⟩).2.1.le,
          ENNReal.toReal_ofReal (hB_props ⟨F.1 g, hS⟩).2.1.le]
    let indG (A : K →L[ℂ] K) : Lp ℂ 2 μ := fiberIndLp G A
    let indF (B : K →L[ℂ] K) : Lp ℂ 2 μ := fiberIndLp F.1 B
    let bK := (exists_hilbertBasis ℂ K).choose_spec.choose
    let Φ (z : ℂ) : ℂ :=
      ∑ B ∈ F.1.range, ∑ A ∈ G.range,
        ((opF_adj z B).comp (opG z A)).operatorTrace *
          ⟪indF B, complexMehlerL2 ι (pisierMobius ε b z) (indG A)⟫_ℂ
    have hΦ_eq_int (z : ℂ) (a_e b_e : ℝ) (ha_e : 1 ≤ a_e) (hb_e : 1 ≤ b_e) :
        ∃ (Hz_car : Ω → SchattenEnd ℂ K a_e ha_e) (Fz_car : Ω → SchattenEnd ℂ K b_e hb_e),
          MemLp Hz_car 2 μ ∧ MemLp Fz_car 2 μ ∧
          (∀ g, (Hz_car g).toContinuousLinearMap =
            complexMehlerSimpleFunc (pisierMobius ε b z) (Gz z) g) ∧
          (∀ g, (Fz_car g).toContinuousLinearMap = Fz z g) ∧
          Φ z = ∫ g, ((adjoint (Fz_car g).toContinuousLinearMap).comp
            (Hz_car g).toContinuousLinearMap).operatorTrace ∂μ := by
      let w := pisierMobius ε b z
      obtain ⟨Hz_car, hHz_mem, hHz_clm⟩ :=
        exists_schattenEnd_memLp_complexMehlerSimpleFunc (Gz z) (hGz_fin z) w a_e ha_e
      let Fz_map (X : K →L[ℂ] K) : SchattenEnd ℂ K b_e hb_e :=
        if hX : X ∈ (Fz z).range then
          ⟨X, mem_schatten_of_finiteRank b_e hb_e (by
            obtain ⟨g₀, rfl⟩ := SimpleFunc.mem_range.1 hX
            exact Module.Finite.iff_fg.2 (hFz_fin z g₀))⟩
        else 0
      let Fz_car : SimpleFunc Ω (SchattenEnd ℂ K b_e hb_e) := (Fz z).map Fz_map
      have hFz_clm (g : Ω) : (Fz_car g).toContinuousLinearMap = Fz z g := by
        simp only [Fz_car, SimpleFunc.map_apply, Fz_map, dite_eq_left ((Fz z).mem_range_self g)]
      refine ⟨Hz_car, Fz_car, hHz_mem, memLp_simpleFunc_stdGaussian_sm Fz_car, hHz_clm, hFz_clm, ?_⟩
      have htc_BA (B A : K →L[ℂ] K) :
          (opF_adj z B).comp (opG z A) ∈
            ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule := by
        have hF_s2 : adjoint (opF_adj z B) ∈
            ((OperatorIdealFamily.schatten ℂ 2 one_le_two).operatorGauge K K).finiteSubmodule := by
          rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply,
            gauge_schatten_adjoint]
          have h1 : opF_adj z B ∈ ((OperatorIdealFamily.schatten ℂ 2
              one_le_two).operatorGauge K K).finiteSubmodule := by
            dsimp only [opF_adj]; split_ifs
            · exact mem_schatten_of_finiteRank 2 one_le_two
                (Module.Finite.iff_fg.2 ((hsvd_fin _ _ _ _ _ _ _).smul _))
            · exact Submodule.zero_mem _
          simpa [OperatorIdealFamily.operatorGauge_apply] using
            OperatorGauge.mem_finiteSubmodule.1 h1
        have hG_s2 : opG z A ∈
            ((OperatorIdealFamily.schatten ℂ 2 one_le_two).operatorGauge K K).finiteSubmodule := by
          dsimp only [opG]; split_ifs
          · exact mem_schatten_of_finiteRank 2 one_le_two
              (Module.Finite.iff_fg.2 ((hsvd_fin _ _ _ _ _ _ _).smul _))
          · exact Submodule.zero_mem _
        simpa only [adjoint_adjoint] using
          adjoint_comp_mem_traceClass_of_holder one_le_two one_le_two (by norm_num) hF_s2 hG_s2
      have htr_ae :
          (fun g ↦ ((adjoint (Fz_car g).toContinuousLinearMap).comp
              (Hz_car g).toContinuousLinearMap).operatorTrace) =ᵐ[μ]
            fun g ↦ ∑ B ∈ F.1.range, ∑ A ∈ G.range,
              ((opF_adj z B).comp (opG z A)).operatorTrace *
                (conj (indF B g) * complexMehlerL2 ι w (indG A) g) := by
        filter_upwards [complexMehlerSimpleFunc_map w G (opG z),
          (eventually_all_finset F.1.range).2 fun B _ ↦ coeFn_fiberIndLp F.1 B] with g hgM hgF
        rw [hFz_clm g, hHz_clm g, hgM]
        have hFz_sum : adjoint (Fz z g) = ∑ B ∈ F.1.range, (conj (indF B g)) • opF_adj z B := by
          rw [Finset.sum_eq_single (F.1 g)]
          · rw [hgF _ (F.1.mem_range_self g), Set.indicator_of_mem rfl, map_one, one_smul]
            dsimp only [Fz, SimpleFunc.map_apply]
            rw [adjoint_adjoint]
          · intro B hB hne
            rw [hgF B hB, Set.indicator_of_notMem (show g ∉ F.1 ⁻¹' {B} from fun h ↦ hne h.symm),
              map_zero, zero_smul]
          · intro h; exact absurd (F.1.mem_range_self g) h
        rw [hFz_sum]
        have hexp :
            (∑ B ∈ F.1.range, (conj (indF B g)) • opF_adj z B).comp
                (∑ A ∈ G.range, (complexMehlerL2 ι w (indG A) g) • opG z A) =
              ∑ B ∈ F.1.range, ∑ A ∈ G.range,
                (conj (indF B g) * complexMehlerL2 ι w (indG A) g) •
                  ((opF_adj z B).comp (opG z A)) := by
          ext v
          simp only [sum_apply, smul_apply, comp_apply, map_sum, map_smul, Finset.smul_sum,
            smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦ by
            rw [mul_comm]
        rw [hexp, ContinuousLinearMap.operatorTrace_finset_sum]
        · refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [ContinuousLinearMap.operatorTrace_finset_sum]
          · exact Finset.sum_congr rfl fun A _ ↦ by
              rw [ContinuousLinearMap.operatorTrace_smul, mul_comm]
          · intro A _
            exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
              (Submodule.smul_mem _ _ (htc_BA B A)) bK
        · intro B _
          exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
            (Submodule.sum_mem _ fun A _ ↦ Submodule.smul_mem _ _ (htc_BA B A)) bK
      symm; rw [integral_congr_ae htr_ae]
      have hint_BA (B A : K →L[ℂ] K) :
          Integrable (fun g ↦ conj (indF B g) * complexMehlerL2 ι w (indG A) g) μ ∧
          ∫ g, conj (indF B g) * complexMehlerL2 ι w (indG A) g ∂μ =
            ⟪indF B, complexMehlerL2 ι w (indG A)⟫_ℂ := by
        have h1 := L2.integrable_inner (𝕜 := ℂ) (indF B) (complexMehlerL2 ι w (indG A))
        have heq (g : Ω) : conj (indF B g) * complexMehlerL2 ι w (indG A) g =
            ⟪indF B g, complexMehlerL2 ι w (indG A) g⟫_ℂ := by
          rw [RCLike.inner_apply]; ring
        simp_rw [heq]; exact ⟨h1, (L2.inner_def (indF B) (complexMehlerL2 ι w (indG A))).symm⟩
      rw [integral_finsetSum _ fun B _ ↦
        integrable_finsetSum _ fun A _ ↦ (hint_BA B A).1.const_mul _]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [integral_finsetSum _ fun A _ ↦ (hint_BA B A).1.const_mul _]
      exact Finset.sum_congr rfl fun A _ ↦ by rw [integral_const_mul, (hint_BA B A).2]
    have hΦ_int (z : ℂ) (a_e b_e : ℝ) (ha_e : 1 ≤ a_e) (hb_e : 1 ≤ b_e)
        (hab_inv : 1 / a_e + 1 / b_e = 1) :
        ‖Φ z‖ ≤ √(∫ g, ((OperatorIdealFamily.schatten ℂ b_e hb_e).gauge (Fz z g)).toReal ^ 2 ∂μ) *
          √(∫ g, ((OperatorIdealFamily.schatten ℂ a_e ha_e).gauge
            (complexMehlerSimpleFunc (pisierMobius ε b z) (Gz z) g)).toReal ^ 2 ∂μ) := by
      obtain ⟨Hz_car, Fz_car, hHz_mem, hFz_mem, hHz_clm, hFz_clm, hΦ_eq⟩ :=
        hΦ_eq_int z a_e b_e ha_e hb_e
      rw [hΦ_eq]
      refine (norm_integral_operatorTrace_le_L2 ha_e hb_e hab_inv hFz_mem hHz_mem).trans_eq ?_
      congr 1
      · congr 1; exact integral_congr_ae (.of_forall fun g ↦ by
          dsimp only; rw [SchattenSpace.norm_def, hFz_clm g])
      · congr 1; exact integral_congr_ae (.of_forall fun g ↦ by
          dsimp only; rw [SchattenSpace.norm_def, hHz_clm g])
    have htr_holo_bdd (B A : K →L[ℂ] K) :
        Differentiable ℂ (fun z ↦ ((opF_adj z B).comp (opG z A)).operatorTrace) ∧
        BddAbove ((fun z ↦ ‖((opF_adj z B).comp (opG z A)).operatorTrace‖) ''
          HadamardThreeLines.verticalClosedStrip 0 1) := by
      dsimp only [opF_adj, opG]
      by_cases hB : B ∈ S_F
      · simp_rw [dite_eq_left hB]
        by_cases hA : A ∈ S_G
        · simp_rw [dite_eq_left hA]
          have htr_sum (z : ℂ) :
              (((nB ⟨B, hB⟩ : ℂ) • svdAnalyticFamily (uB ⟨B, hB⟩) (bB ⟨B, hB⟩)
                  (fun l ↦ sB ⟨B, hB⟩ l / nB ⟨B, hB⟩) q₀ 2 q z).comp
                ((nA ⟨A, hA⟩ : ℂ) • svdAnalyticFamily (bA ⟨A, hA⟩) (uA ⟨A, hA⟩)
                  (fun k ↦ sA ⟨A, hA⟩ k / nA ⟨A, hA⟩) p₀ 2 p z)).operatorTrace =
              ∑ l : Fin (rB ⟨B, hB⟩), ∑ k : Fin (rA ⟨A, hA⟩),
                ((nB ⟨B, hB⟩ : ℂ) * (nA ⟨A, hA⟩ : ℂ) *
                  ⟪uB ⟨B, hB⟩ l, uA ⟨A, hA⟩ k⟫_ℂ * ⟪bA ⟨A, hA⟩ k, bB ⟨B, hB⟩ l⟫_ℂ) *
                Complex.exp ((Real.log (sB ⟨B, hB⟩ l / nB ⟨B, hB⟩) : ℂ) * (q : ℂ) *
                  ((1 - z) / (q₀ : ℂ) + z / ((2 : ℝ) : ℂ))) *
                Complex.exp ((Real.log (sA ⟨A, hA⟩ k / nA ⟨A, hA⟩) : ℂ) * (p : ℂ) *
                  ((1 - z) / (p₀ : ℂ) + z / ((2 : ℝ) : ℂ))) := by
            rw [svdAnalyticFamily_def, svdAnalyticFamily_def]
            have hprod :
                ((nB ⟨B, hB⟩ : ℂ) • ∑ l, Complex.exp ((Real.log (sB ⟨B, hB⟩ l / nB ⟨B, hB⟩) : ℂ) *
                    (q : ℂ) * ((1 - z) / (q₀ : ℂ) + z / ((2 : ℝ) : ℂ))) •
                    InnerProductSpace.rankOne ℂ (bB ⟨B, hB⟩ l) (uB ⟨B, hB⟩ l)).comp
                  ((nA ⟨A, hA⟩ : ℂ) • ∑ k, Complex.exp ((Real.log (sA ⟨A, hA⟩ k / nA ⟨A, hA⟩) : ℂ) *
                    (p : ℂ) * ((1 - z) / (p₀ : ℂ) + z / ((2 : ℝ) : ℂ))) •
                    InnerProductSpace.rankOne ℂ (uA ⟨A, hA⟩ k) (bA ⟨A, hA⟩ k)) =
                ∑ l, ∑ k, ((nB ⟨B, hB⟩ : ℂ) * (nA ⟨A, hA⟩ : ℂ) *
                  ⟪uB ⟨B, hB⟩ l, uA ⟨A, hA⟩ k⟫_ℂ *
                  Complex.exp ((Real.log (sB ⟨B, hB⟩ l / nB ⟨B, hB⟩) : ℂ) * (q : ℂ) *
                    ((1 - z) / (q₀ : ℂ) + z / ((2 : ℝ) : ℂ))) *
                  Complex.exp ((Real.log (sA ⟨A, hA⟩ k / nA ⟨A, hA⟩) : ℂ) * (p : ℂ) *
                    ((1 - z) / (p₀ : ℂ) + z / ((2 : ℝ) : ℂ)))) •
                  InnerProductSpace.rankOne ℂ (bB ⟨B, hB⟩ l) (bA ⟨A, hA⟩ k) := by
              ext v; simp only [Finset.smul_sum, sum_apply, smul_apply, comp_apply, map_sum,
                map_smul, InnerProductSpace.rankOne_apply, smul_smul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
                congr 1; ring
            have hrk_tc (x y : K) : InnerProductSpace.rankOne ℂ x y ∈
                ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule := by
              rw [← OperatorIdealFamily.schatten_one (𝕜 := ℂ)]
              exact mem_schatten_of_finiteRank 1 le_rfl
                (Module.Finite.iff_fg.2 (hasFiniteRange_rankOne x y))
            rw [hprod, ContinuousLinearMap.operatorTrace_finset_sum]
            · refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [ContinuousLinearMap.operatorTrace_finset_sum]
              · exact Finset.sum_congr rfl fun k _ ↦ by
                  rw [ContinuousLinearMap.operatorTrace_smul,
                    ContinuousLinearMap.operatorTrace_rankOne]; ring
              · intro k _
                exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
                  (Submodule.smul_mem _ _ (hrk_tc _ _)) bK
            · intro l _
              exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
                (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hrk_tc _ _)) bK
          simp_rw [htr_sum]; refine ⟨by fun_prop, ?_⟩
          have hexp_bdd {x a a₀ : ℝ} :
              ∃ C ≥ 0, ∀ z ∈ HadamardThreeLines.verticalClosedStrip 0 1,
                ‖Complex.exp ((Real.log x : ℂ) * (a : ℂ) *
                  ((1 - z) / (a₀ : ℂ) + z / ((2 : ℝ) : ℂ)))‖ ≤ C := by
            let u₀ := Real.log x * (a / a₀); let v₀ := Real.log x * (a / 2)
            refine ⟨Real.exp (max u₀ v₀), by positivity, fun z hz ↦ ?_⟩
            rw [Complex.norm_exp, Real.exp_le_exp]
            have hre : ((Real.log x : ℂ) * (a : ℂ) *
                ((1 - z) / (a₀ : ℂ) + z / ((2 : ℝ) : ℂ))).re =
                u₀ * (1 - z.re) + v₀ * z.re := by
              rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero, Complex.add_re, Complex.div_ofReal_re, Complex.div_ofReal_re,
                Complex.sub_re, Complex.one_re]
              dsimp only [u₀, v₀]; ring
            rw [hre]
            nlinarith [mul_le_mul_of_nonneg_right (le_max_left u₀ v₀) (sub_nonneg.2 hz.2),
              mul_le_mul_of_nonneg_right (le_max_right u₀ v₀) hz.1]
          choose C1 hC1_nn hC1 using fun l : Fin (rB ⟨B, hB⟩) ↦
            hexp_bdd (x := sB ⟨B, hB⟩ l / nB ⟨B, hB⟩) (a := q) (a₀ := q₀)
          choose C2 _ hC2 using fun k : Fin (rA ⟨A, hA⟩) ↦
            hexp_bdd (x := sA ⟨A, hA⟩ k / nA ⟨A, hA⟩) (a := p) (a₀ := p₀)
          refine ⟨∑ l, ∑ k, ‖(nB ⟨B, hB⟩ : ℂ) * (nA ⟨A, hA⟩ : ℂ) *
              ⟪uB ⟨B, hB⟩ l, uA ⟨A, hA⟩ k⟫_ℂ * ⟪bA ⟨A, hA⟩ k, bB ⟨B, hB⟩ l⟫_ℂ‖ * C1 l * C2 k, ?_⟩
          rintro _ ⟨z, hz, rfl⟩
          exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun l _ ↦
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
              rw [norm_mul, norm_mul]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hC1 l z hz) (norm_nonneg _))
                (hC2 k z hz) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hC1_nn l))
        · simp_rw [dite_eq_right hA, comp_zero, ContinuousLinearMap.operatorTrace_zero]
          exact ⟨differentiable_const 0, 0, by rintro _ ⟨_, _, rfl⟩; simp⟩
      · simp_rw [dite_eq_right hB, zero_comp, ContinuousLinearMap.operatorTrace_zero]
        exact ⟨differentiable_const 0, 0, by rintro _ ⟨_, _, rfl⟩; simp⟩
    have hmob_ball : Set.MapsTo (pisierMobius ε b)
        (HadamardThreeLines.verticalClosedStrip 0 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_pisierMobius_le hε hz).trans_lt (by norm_num)
    have hstrip_sub : HadamardThreeLines.verticalStrip 0 1 ⊆
        HadamardThreeLines.verticalClosedStrip 0 1 := fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩
    have hcl_sub : closure (HadamardThreeLines.verticalStrip 0 1) ⊆
        HadamardThreeLines.verticalClosedStrip 0 1 :=
      (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.2 hstrip_sub
    have hclosed_sub : HadamardThreeLines.verticalClosedStrip 0 1 ⊆
        HadamardThreeLines.verticalStrip (-1 / 2) (3 / 2) := fun z hz ↦
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hΦ_diff : DiffContOnCl ℂ Φ (HadamardThreeLines.verticalStrip 0 1) := by
      have hdiff_sum (s : Finset (K →L[ℂ] K)) (f : (K →L[ℂ] K) → ℂ → ℂ)
          (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) (HadamardThreeLines.verticalStrip 0 1)) :
          DifferentiableOn ℂ (fun z ↦ ∑ i ∈ s, f i z) (HadamardThreeLines.verticalStrip 0 1) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i₀ t hi₀ ih =>
          have heq : (fun z ↦ ∑ i ∈ insert i₀ t, f i z) =
              f i₀ + fun z ↦ ∑ i ∈ t, f i z := by
            funext z; rw [Finset.sum_insert hi₀, Pi.add_apply]
          exact heq ▸ (hf i₀ (Finset.mem_insert_self i₀ t)).add
            (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have hcont_sum (s : Finset (K →L[ℂ] K)) (f : (K →L[ℂ] K) → ℂ → ℂ)
          (hf : ∀ i ∈ s, ContinuousOn (f i) (closure (HadamardThreeLines.verticalStrip 0 1))) :
          ContinuousOn (fun z ↦ ∑ i ∈ s, f i z)
            (closure (HadamardThreeLines.verticalStrip 0 1)) := by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; fun_prop
        | @insert i₀ t hi₀ ih =>
          have heq : (fun z ↦ ∑ i ∈ insert i₀ t, f i z) =
              f i₀ + fun z ↦ ∑ i ∈ t, f i z := by
            funext z; rw [Finset.sum_insert hi₀, Pi.add_apply]
          exact heq ▸ (hf i₀ (Finset.mem_insert_self i₀ t)).add
            (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      dsimp only [Φ]
      refine ⟨hdiff_sum F.1.range _ fun B _ ↦ hdiff_sum G.range _ fun A _ ↦ ?_,
        hcont_sum F.1.range _ fun B _ ↦ hcont_sum G.range _ fun A _ ↦ ?_⟩
      · exact (htr_holo_bdd B A).1.differentiableOn.mul <|
          (differentiableOn_inner_complexMehlerL2 (indF B) (indG A)).comp
            ((differentiableOn_pisierMobius ε b).mono (hstrip_sub.trans hclosed_sub))
            (hmob_ball.mono_left hstrip_sub)
      · exact (htr_holo_bdd B A).1.continuous.continuousOn.mul <|
          (differentiableOn_inner_complexMehlerL2 (indF B) (indG A)).continuousOn.comp
            ((differentiableOn_pisierMobius ε b).continuousOn.mono (hcl_sub.trans hclosed_sub))
            (hmob_ball.mono_left hcl_sub)
    have hΦ_bdd : BddAbove ((norm ∘ Φ) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
      choose M hM using fun p : (K →L[ℂ] K) × (K →L[ℂ] K) ↦ (htr_holo_bdd p.1 p.2).2
      refine ⟨∑ B ∈ F.1.range, ∑ A ∈ G.range, max 0 (M (B, A)) * (‖indF B‖ * ‖indG A‖), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hw1 : ‖pisierMobius ε b z‖ ≤ 1 := (norm_pisierMobius_le hε hz).trans (by norm_num)
      refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun B _ ↦
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun A _ ↦ ?_
      rw [norm_mul]
      exact mul_le_mul ((hM (B, A) ⟨z, hz, rfl⟩).trans (le_max_right _ _))
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (((complexMehlerL2 ι (pisierMobius ε b z)).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (norm_complexMehlerL2_le hw1)))
          (norm_nonneg _))) (norm_nonneg _) (le_max_left _ _)
    have hΦ_re0 (z : ℂ) (hz : z ∈ re ⁻¹' {0}) : ‖Φ z‖ ≤ L_G * L_F := by
      have hz0 : z.re = 0 := hz
      obtain ⟨r, hr_le, hr_eq⟩ := pisierMobius_re_zero_eq_real hε hz0
      have hF0 := hFz_edge z q₀ hq₀ fun B ↦ by
        rw [gauge_schatten_svdAnalyticFamily_re_zero (huB B) (hbB B)
          (fun l ↦ div_pos (hsB B l) (hB_props B).2.1) hq₀ hq hz0]
        have hposB : 0 < ((OperatorIdealFamily.schatten ℂ q hq).gauge (adjoint B.1)).toReal := by
          rw [gauge_schatten_adjoint]; exact (hB_props B).2.1
        have hfinB : (OperatorIdealFamily.schatten ℂ q hq).gauge (adjoint B.1) < ∞ := by
          rw [gauge_schatten_adjoint]; exact (hB_props B).2.2
        have hu := hgauge_unit hq (hB_adj_svd B) hposB hfinB
        simp only [gauge_schatten_adjoint] at hu
        rw [hu, ENNReal.one_rpow]
      have hG0 := hGz_edge z p₀ hp₀.le fun A ↦ by
        rw [gauge_schatten_svdAnalyticFamily_re_zero (hbA A) (huA A)
          (fun k ↦ div_pos (hsA A k) (hA_props A).2.1) hp₀.le hp.le hz0,
          hgauge_unit hp.le (hA_svd A) (hA_props A).2.1 (hA_props A).2.2, ENNReal.one_rpow]
      refine (hΦ_int z p₀ q₀ hp₀.le hq₀ hp₀q₀_inv).trans ?_
      rw [hF0, Real.sqrt_sq (Real.sqrt_nonneg _), hr_eq, mul_comm L_G L_F]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_sqrt
        (integral_sq_gauge_schatten_complexMehlerSimpleFunc_ofReal_le (Gz z) (hGz_fin z)
          (hr_le.trans (by norm_num)) p₀ hp₀.le)).trans_eq
        (by rw [hG0, Real.sqrt_sq (Real.sqrt_nonneg _)])
    have hΦ_re1 (z : ℂ) (hz : z ∈ re ⁻¹' {1}) : ‖Φ z‖ ≤ L_G * L_F := by
      have hz1 : z.re = 1 := hz
      have hw1 : ‖pisierMobius ε b z‖ ≤ 1 :=
        (norm_pisierMobius_le hε ⟨by linarith, by linarith⟩).trans (by norm_num)
      have hF1 := hFz_edge z 2 one_le_two fun B ↦ by
        rw [gauge_schatten_svdAnalyticFamily_re_one (huB B) (hbB B)
          (fun l ↦ div_pos (hsB B l) (hB_props B).2.1) one_le_two hq hz1]
        have hposB : 0 < ((OperatorIdealFamily.schatten ℂ q hq).gauge (adjoint B.1)).toReal := by
          rw [gauge_schatten_adjoint]; exact (hB_props B).2.1
        have hfinB : (OperatorIdealFamily.schatten ℂ q hq).gauge (adjoint B.1) < ∞ := by
          rw [gauge_schatten_adjoint]; exact (hB_props B).2.2
        have hu := hgauge_unit hq (hB_adj_svd B) hposB hfinB
        simp only [gauge_schatten_adjoint] at hu
        rw [hu, ENNReal.one_rpow]
      have hG1 := hGz_edge z 2 one_le_two fun A ↦ by
        rw [gauge_schatten_svdAnalyticFamily_re_one (hbA A) (huA A)
          (fun k ↦ div_pos (hsA A k) (hA_props A).2.1) one_le_two hp.le hz1,
          hgauge_unit hp.le (hA_svd A) (hA_props A).2.1 (hA_props A).2.2, ENNReal.one_rpow]
      refine (hΦ_int z 2 2 one_le_two one_le_two (by norm_num)).trans ?_
      rw [hF1, Real.sqrt_sq (Real.sqrt_nonneg _), mul_comm L_G L_F]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_sqrt
        (integral_sq_gauge_schatten_two_complexMehlerSimpleFunc_le (Gz z) (hGz_fin z)
          hw1)).trans_eq
        (by rw [hG1, Real.sqrt_sq (Real.sqrt_nonneg _)])
    have hΦ_theta_le : ‖Φ (θ : ℂ)‖ ≤ L_G * L_F := by
      have hθ_mem : (θ : ℂ) ∈ HadamardThreeLines.verticalClosedStrip 0 1 :=
        ⟨by simpa using hθ.1.le, by simpa using hθ.2.le⟩
      have h3 := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' Φ
        hθ_mem hΦ_diff hΦ_bdd hΦ_re0 hΦ_re1
      have hM_nn : 0 ≤ L_G * L_F := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Complex.ofReal_re, ← Real.rpow_add_of_nonneg hM_nn (sub_nonneg.2 hθ.2.le) hθ.1.le,
        sub_add_cancel, Real.rpow_one] at h3
      exact h3
    obtain ⟨Hz_car, Fz_car, hHz_mem, hFz_mem, hHz_clm, hFz_clm, hΦ_eq⟩ :=
      hΦ_eq_int (θ : ℂ) p q hp.le hq
    have hGz_theta : Gz (θ : ℂ) = G := SimpleFunc.ext fun g ↦ hopG_theta (G g) (G.mem_range_self g)
    have hFz_theta : Fz (θ : ℂ) = F.1 :=
      SimpleFunc.ext fun g ↦ hopF_theta (F.1 g) (F.1.mem_range_self g)
    have hHz_eq (g : Ω) : (Hz_car g).toContinuousLinearMap = (H_p g).toContinuousLinearMap := by
      rw [hHz_clm g, hGz_theta, hH_clm g]
    have hFz_eq (g : Ω) : (Fz_car g).toContinuousLinearMap = F.1 g := by rw [hFz_clm g, hFz_theta]
    have hsymm := norm_integral_operatorTrace_symm_sm hp.le hq hpq_inv hHz_mem hFz_mem
    simp_rw [hFz_eq, hHz_eq] at hsymm hΦ_eq
    rw [hsymm, ← hΦ_eq]
    exact hΦ_theta_le
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  calc ∫ g, ((OperatorIdealFamily.schatten ℂ p hp.le).gauge
          (complexMehlerSimpleFunc (pisierMobius ε b (θ : ℂ)) G g)).toReal ^ 2 ∂μ
      = ∫ g, ‖H_p g‖ ^ 2 ∂μ := integral_congr_ae (.of_forall fun g ↦ by
          dsimp only; rw [← hH_clm g, ← SchattenSpace.norm_def])
    _ ≤ _ := hsq

end SchattenMehler

end PaperLib
