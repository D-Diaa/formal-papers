/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedComposition.Basic
public import PaperLib.Analysis.Complex.WeightedComposition.EssentiallyLinearFractional

import PaperLib.Analysis.Fredholm.AnalyticResolvent
import PaperLib.Analysis.Complex.WeightedComposition.ParabolicPerturbation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Connected.PathConnected

/-!
# Spectra of Parabolic Essentially Linear Fractional Composition Operators

This module proves Bourdon's parabolic spectral theorem (Bourdon 2012, *J. Operator Theory* 67(2),
537–560, Theorem 3.3) for composition operators `C_φ` on the Hardy Hilbert space
`TauCeti.HardySpace` (`H²`) induced by parabolic essentially linear fractional self-maps of
`Metric.ball (0 : ℂ) 1` fixing `1` with positive second-derivative real part, derives consequences
for `C^2` boundary symbols, scalar multiples `c • C_φ`, Fredholm essential spectra, and the
canonical linear-fractional model `PaperLib.Complex.parabolicLinFrac`, and records explicit
eigenfunction witnesses and a hyperbolic hypothesis-sharpness counterexample:

1. **Bourdon's parabolic essentially linear fractional spectrum theorem**:
   `PaperLib.HardySpace.bourdon_parabolic_essentiallyLinearFractional_spectrum` combines the compact
   perturbation identity `C_φ.essentialSpectrum ℂ = {e^{-s t} : t ≥ 0} ∪ {0}` from
   `PaperLib.Analysis.Complex.WeightedComposition.ParabolicPerturbation`, path-connectedness of the
   spiral complement, the Analytic Fredholm Theorem + Fredholm index constancy on the complement,
   and parabolic semigroup scaling of eigenvalues into `approximatePointSpectrum` to establish
   `spectrum ℂ C_φ = C_φ.essentialSpectrum ℂ = {e^{-s t} : t ≥ 0} ∪ {0}`.
2. **Boundary-jet, scalar-multiple, and linear-fractional consequences**:
   `PaperLib.HardySpace.bourdon_parabolic_contDiffAt_spectrum`,
   `PaperLib.HardySpace.bourdon_parabolic_smul_spectrum`,
   `PaperLib.HardySpace.bourdon_parabolic_essentialSpectrum_eq_spectrum`, and
   `PaperLib.HardySpace.bourdon_parabolic_parabolicLinFrac_spectrum`.
3. **Explicit bounded eigenfunctions and hyperbolic sharpness counterexample**:
   `PaperLib.HardySpace.parabolicLinFrac_hasEigenvalue_exp`,
   `PaperLib.HardySpace.parabolicLinFrac_spiral_subset_spectrum`,
   `PaperLib.HardySpace.two_div_three_sub_hasEigenvalue_neg_one`,
   `PaperLib.HardySpace.neg_one_mem_spectrum_two_div_three_sub`,
   `PaperLib.HardySpace.spectrum_two_div_three_sub_ne_spiral`, and
   `PaperLib.HardySpace.two_div_three_sub_tendsto_and_spectrum_ne_spiral`.

## Main results

* `PaperLib.HardySpace.bourdon_parabolic_essentiallyLinearFractional_spectrum`
* `PaperLib.HardySpace.bourdon_parabolic_contDiffAt_spectrum`,
  `PaperLib.HardySpace.bourdon_parabolic_smul_spectrum`,
  `PaperLib.HardySpace.bourdon_parabolic_essentialSpectrum_eq_spectrum`,
  `PaperLib.HardySpace.bourdon_parabolic_parabolicLinFrac_spectrum`
* `PaperLib.HardySpace.parabolicLinFrac_hasEigenvalue_exp`,
  `PaperLib.HardySpace.parabolicLinFrac_spiral_subset_spectrum`,
  `PaperLib.HardySpace.two_div_three_sub_hasEigenvalue_neg_one`,
  `PaperLib.HardySpace.neg_one_mem_spectrum_two_div_three_sub`,
  `PaperLib.HardySpace.spectrum_two_div_three_sub_ne_spiral`,
  `PaperLib.HardySpace.two_div_three_sub_tendsto_and_spectrum_ne_spiral`

## References

* P. S. Bourdon, *J. Operator Theory* **67** (2012), no. 2, 537–560.
* P. S. Bourdon, *Components of linear-fractional composition operators*, J. Math. Anal. Appl.
  **279** (2003), no. 1, 228–245, `doi:10.1016/s0022-247x(03)00004-0`.
* P. S. Bourdon and J. H. Shapiro, *Cyclic phenomena for composition operators*, Memoirs of the
  American Mathematical Society (1997), `doi:10.1090/memo/0596`.
* C. C. Cowen, *Linear fractional composition operators on H²*, Integral Equations and Operator
  Theory **11** (1988), 151–160, `doi:10.1007/bf01272115`.
* J. H. Shapiro, *Composition Operators and Classical Function Theory*, Springer, 1993,
  `doi:10.1007/978-1-4612-0887-7`.
* F. Bracci, M. D. Contreras, and S. Díaz-Madrigal, *Continuous Semigroups of Holomorphic Self-maps
  of the Unit Disc*, Springer, 2020, `doi:10.1007/978-3-030-36782-4`.
* A. Böttcher and B. Silbermann, *Analysis of Toeplitz Operators*, Springer, 1990,
  `doi:10.1007/978-3-662-02652-6`.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise

namespace PaperLib.HardySpace

open _root_.TauCeti _root_.TauCeti.HardySpace

/-! ### Section 1: Bourdon's Parabolic Essentially Linear Fractional Spectrum Theorem -/

section BourdonParabolicSpectrum

private lemma joinedIn_norm_gt_one_to_imag_pole {z : ℂ} (hz : 2 ≤ ‖z‖) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (him : 0 ≤ σ * z.im) :
    JoinedIn {u : ℂ | 1 < ‖u‖} z (((2 * σ : ℝ) : ℂ) * Complex.I) := by
  let f : ℝ → ℂ := fun θ ↦
    ((1 - θ : ℝ) : ℂ) * z + (θ : ℂ) * (((2 * σ : ℝ) : ℂ) * Complex.I)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  refine JoinedIn.ofLine hf_cont.continuousOn (by simp [f]) (by simp [f]) ?_
  rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
  rw [Set.mem_ofPred_eq]
  have hz_sq : 4 ≤ ‖z‖ ^ 2 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ zero_le_two hz 2
  have hsq_eq : ‖f θ‖ ^ 2 =
      (1 - θ) ^ 2 * ‖z‖ ^ 2 + 4 * θ * (1 - θ) * (σ * z.im) + 4 * θ ^ 2 * σ ^ 2 := by
    simp only [f, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have h1 : 0 ≤ 4 * θ * (1 - θ) * (σ * z.im) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hθ0) (by linarith)) him
  have h2 : 4 * (1 - θ) ^ 2 ≤ (1 - θ) ^ 2 * ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg (1 - θ)]
  have hsq_gt : 1 ^ 2 < ‖f θ‖ ^ 2 := by
    rw [hsq_eq, hσ, mul_one]
    nlinarith [sq_nonneg (1 - 2 * θ)]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_gt

private lemma isPathConnected_compl_parabolicSpiral {s : ℂ} (hs : 0 < s.re) :
    IsPathConnected ({w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0})ᶜ := by
  set S_sp : Set ℂ := {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0}
  have hext_sub : {u : ℂ | 1 < ‖u‖} ⊆ S_spᶜ := by
    rintro u hu (⟨t, ht, rfl⟩ | rfl)
    · rw [Set.mem_ofPred_eq, Complex.norm_exp] at hu
      have hre : (-s * (t : ℂ)).re = -s.re * t := by simp [Complex.mul_re]
      have hle1 : Real.exp ((-s * (t : ℂ)).re) ≤ 1 := by
        rw [hre, Real.exp_le_one_iff]
        nlinarith
      linarith
    · rw [Set.mem_ofPred_eq, norm_zero] at hu
      linarith
  have h2_mem : (2 : ℂ) ∈ S_spᶜ := hext_sub (by rw [Set.mem_ofPred_eq]; norm_num)
  refine ⟨(2 : ℂ), h2_mem, fun y hy ↦ ?_⟩
  have hy0 : y ≠ 0 := fun h0 ↦ hy (Or.inr (mem_singleton_iff.mpr h0))
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  set T : ℝ := max 0 (Real.log (2 / ‖y‖) / s.re)
  have hT0 : 0 ≤ T := le_max_left _ _
  set z₁ : ℂ := y * Complex.exp (s * (T : ℂ))
  have hz₁_ge : 2 ≤ ‖z₁‖ := by
    have hlog_le : Real.log (2 / ‖y‖) ≤ s.re * T :=
      (div_le_iff₀' hs).mp (le_max_right _ _)
    have hexp_ge : 2 / ‖y‖ ≤ Real.exp (s.re * T) := by
      simpa only [Real.exp_log (div_pos zero_lt_two hy_pos)] using
        Real.exp_le_exp.mpr hlog_le
    have hmul_ge : 2 ≤ Real.exp (s.re * T) * ‖y‖ := (div_le_iff₀ hy_pos).mp hexp_ge
    dsimp only [z₁]
    rw [norm_mul, Complex.norm_exp,
      show (s * (T : ℂ)).re = s.re * T by simp [Complex.mul_re]]
    linarith
  let f₁ : ℝ → ℂ := fun θ ↦ y * Complex.exp (s * ((θ * T : ℝ) : ℂ))
  have hf₁_cont : Continuous f₁ := by dsimp [f₁]; fun_prop
  have hj₁ : JoinedIn S_spᶜ y z₁ := by
    refine JoinedIn.ofLine hf₁_cont.continuousOn (by simp [f₁]) (by simp [f₁, z₁]) ?_
    rintro _ ⟨θ, ⟨hθ0, _⟩, rfl⟩ hmem
    rcases hmem with ⟨t, ht, hft⟩ | hf0
    · have hy_eq : y = Complex.exp (-s * ((t + θ * T : ℝ) : ℂ)) := by
        have hcancel : y = f₁ θ * Complex.exp (-(s * ((θ * T : ℝ) : ℂ))) := by
          dsimp only [f₁]
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
        rw [hcancel, hft, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      exact hy (Or.inl ⟨t + θ * T, by positivity, hy_eq⟩)
    · rw [mem_singleton_iff] at hf0
      exact mul_ne_zero hy0 (Complex.exp_ne_zero _) hf0
  set σ : ℝ := if 0 ≤ z₁.im then 1 else -1
  have hσ : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have him₁ : 0 ≤ σ * z₁.im := by dsimp [σ]; split_ifs with h <;> linarith
  have him₂ : 0 ≤ σ * (2 : ℂ).im := by simp
  have hj₂ : JoinedIn S_spᶜ z₁ (2 : ℂ) :=
    ((joinedIn_norm_gt_one_to_imag_pole hz₁_ge hσ him₁).trans
      (joinedIn_norm_gt_one_to_imag_pole (by norm_num : 2 ≤ ‖(2 : ℂ)‖) hσ him₂).symm).mono
      hext_sub
  exact (hj₁.trans hj₂).symm

private lemma bijective_sub_iff_notMem_spectrum
    (C : HardySpace →L[ℂ] HardySpace) (z : ℂ) :
    Function.Bijective (z • (1 : HardySpace →L[ℂ] HardySpace) - C) ↔
      z ∉ spectrum ℂ C := by
  set Az : HardySpace →L[ℂ] HardySpace := z • (1 : HardySpace →L[ℂ] HardySpace) - C
  have hAz_eq : algebraMap ℂ (HardySpace →L[ℂ] HardySpace) z - C = Az := by
    rw [Algebra.algebraMap_eq_smul_one]
  rw [spectrum.notMem_iff, hAz_eq]
  constructor
  · intro hbij
    let e : HardySpace ≃L[ℂ] HardySpace :=
      ContinuousLinearEquiv.ofBijective Az
        (LinearMap.ker_eq_bot.mpr hbij.injective)
        (LinearMap.range_eq_top.mpr hbij.surjective)
    exact ⟨⟨(e : HardySpace →L[ℂ] HardySpace), (e.symm : HardySpace →L[ℂ] HardySpace),
      ContinuousLinearMap.ext e.right_inv, ContinuousLinearMap.ext e.left_inv⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(↑u⁻¹ : HardySpace →L[ℂ] HardySpace) y, ?_⟩⟩
    · have h1 := DFunLike.congr_fun u.inv_mul x
      have h2 := DFunLike.congr_fun u.inv_mul y
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        one_apply_eq_self, hu] at h1 h2
      rw [← h1, ← h2, hxy]
    · have h1 := DFunLike.congr_fun u.mul_inv y
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        one_apply_eq_self, hu] using h1

/-- **Bourdon's Parabolic Essentially Linear Fractional Spectrum Theorem** (Bourdon 2012,
*J. Operator Theory* 67(2), 537–560, Theorem 3.3): if `φ` is an essentially linear fractional
self-map of `Metric.ball (0 : ℂ) 1` fixing `1` (`φ(z) → 1` as `z → 1` in `ball 0 1`) of
parabolic type (`φ'(z) → 1` as `z → 1` in `ball 0 1`) whose second derivative approaches `s` at
`1` within `ball 0 1` with `0 < s.re`, then both the spectrum and the essential spectrum of the
composition operator `C_φ` on `HardySpace` equal the logarithmic spiral
`{e^{-s t} : t ≥ 0} ∪ {0}`. -/
theorem bourdon_parabolic_essentiallyLinearFractional_spectrum
    {φ : ℂ → ℂ} (hφ : PaperLib.Complex.IsEssentiallyLinearFractional φ)
    (hfix : Filter.Tendsto φ (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Filter.Tendsto (deriv φ) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 1))
    {s : ℂ} (hs_lim : Filter.Tendsto (iteratedDeriv 2 φ) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 s))
    (hs_re : 0 < s.re) :
    spectrum ℂ (compositionOp φ hφ.differentiableOn hφ.mapsTo) =
        {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0} ∧
      (compositionOp φ hφ.differentiableOn hφ.mapsTo).essentialSpectrum ℂ =
        {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0} := by
  set C := compositionOp φ hφ.differentiableOn hφ.mapsTo
  set S_sp : Set ℂ := {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0}
  have hess : C.essentialSpectrum ℂ = S_sp :=
    essentialSpectrum_compositionOp_parabolic_elf hφ hfix hderiv hs_lim hs_re
  refine ⟨Subset.antisymm ?_ (hess ▸ ContinuousLinearMap.essentialSpectrum_subset_spectrum C),
    hess⟩
  intro μ hμ_spec
  by_contra hμ_not
  set U : Set ℂ := S_spᶜ
  have hU_open : IsOpen U := by
    rw [show U = (C.essentialSpectrum ℂ)ᶜ by rw [hess]]
    exact (ContinuousLinearMap.isCompact_essentialSpectrum C).isClosed.isOpen_compl
  have hU_conn : IsConnected U := (isPathConnected_compl_parabolicSpiral hs_re).isConnected
  let T : ℂ → HardySpace →L[ℂ] HardySpace :=
    fun z ↦ z • (1 : HardySpace →L[ℂ] HardySpace) - C
  have hT_diff : DifferentiableOn ℂ T U :=
    ((differentiable_id.smul_const (1 : HardySpace →L[ℂ] HardySpace)).sub
      (differentiable_const C)).differentiableOn
  have hT_fred : ∀ z ∈ U, (T z).IsFredholm := fun z hzU ↦ by
    have hz_not_ess : z ∉ C.essentialSpectrum ℂ := by rwa [hess]
    have hfred_sub : (C - z • (1 : HardySpace →L[ℂ] HardySpace)).IsFredholm :=
      not_not.mp (ContinuousLinearMap.mem_essentialSpectrum_iff.not.mp hz_not_ess)
    have hneg : T z = -(C - z • (1 : HardySpace →L[ℂ] HardySpace)) := by dsimp [T]; abel
    exact hneg ▸ hfred_sub.neg
  set R_hi : ℝ := ‖C‖ * ‖(1 : HardySpace →L[ℂ] HardySpace)‖ + 2
  have hR_hi_pos : 0 < R_hi := by dsimp [R_hi]; positivity
  have hR_hi_gt1 : 1 < R_hi := by
    dsimp [R_hi]
    linarith [mul_nonneg (norm_nonneg C) (norm_nonneg (1 : HardySpace →L[ℂ] HardySpace))]
  set z_star : ℂ := (R_hi : ℂ)
  have hz_star_norm : ‖z_star‖ = R_hi := by
    rw [Complex.norm_real, Real.norm_of_nonneg hR_hi_pos.le]
  have hz_star_U : z_star ∈ U := by
    rintro (⟨t, ht, hzt⟩ | hz0)
    · have hn := congrArg norm hzt
      rw [hz_star_norm, Complex.norm_exp,
        show (-s * (t : ℂ)).re = -s.re * t by simp [Complex.mul_re]] at hn
      have hle1 : Real.exp (-s.re * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    · rw [mem_singleton_iff] at hz0
      have hn := congrArg norm hz0
      rw [hz_star_norm, norm_zero] at hn
      linarith
  have hz_star_not_spec : z_star ∉ spectrum ℂ C := fun hz_in ↦ by
    have hle := spectrum.norm_le_norm_mul_of_mem hz_in
    rw [hz_star_norm] at hle
    dsimp [R_hi] at hle
    linarith
  have hbij_star : Function.Bijective (T z_star) :=
    (bijective_sub_iff_notMem_spectrum C z_star).mpr hz_star_not_spec
  have hdich := (PaperLib.ContinuousLinearMap.analytic_fredholm_dichotomy hU_open hU_conn hT_diff
    hT_fred).resolve_left fun hall ↦ hall z_star hz_star_U hbij_star
  obtain ⟨_, _, _, _, _, _, _, _, _, hpole⟩ := hdich
  have hμU : μ ∈ U := hμ_not
  have hμ_not_bij : ¬ Function.Bijective (T μ) :=
    mt (bijective_sub_iff_notMem_spectrum C μ).mp (not_not.mpr hμ_spec)
  have hμ_sing : μ ∈ PaperLib.ContinuousLinearMap.fredholmSingularSet U T := ⟨hμU, hμ_not_bij⟩
  obtain ⟨_, _, _, _, W, hW_open, hμW, hWU, hWS, _⟩ := hpole μ hμ_sing
  have hidx0 : (T μ).index = 0 :=
    (PaperLib.ContinuousLinearMap.index_eq_of_differentiableOn_isFredholm hU_conn.isPreconnected
      hT_diff hT_fred hμU hz_star_U).trans ((T z_star).index_eq_zero_of_bijective hbij_star)
  have hnot_inj : ¬ Function.Injective (T μ) := fun hinj ↦
    hμ_not_bij (((hT_fred μ hμU).isInvertible_of_injective_of_index_eq_zero
      hinj hidx0).bijective)
  have hker_ne : LinearMap.ker (T μ).toLinearMap ≠ ⊥ := mt LinearMap.ker_eq_bot.mp hnot_inj
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hCv : C v = μ • v := by
    have h0 : T μ v = 0 := LinearMap.mem_ker.mp hv_ker
    dsimp only [T] at h0
    rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at h0
    exact h0.symm
  have hμ_eig : Module.End.HasEigenvalue C.toLinearMap μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hCv, hv_ne⟩
  have hray_cont : Continuous fun t : ℝ ↦ μ * Complex.exp (-s * (t : ℂ)) := by fun_prop
  have hray_zero : μ * Complex.exp (-s * ((0 : ℝ) : ℂ)) ∈ W := by simpa using hμW
  obtain ⟨δ, hδ, hray_W⟩ := Metric.mem_nhds_iff.mp
    (hray_cont.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hray_zero))
  set t₀ : ℝ := δ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ
  have hw₀_W : μ * Complex.exp (-s * (t₀ : ℂ)) ∈ W :=
    hray_W (by rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos ht₀_pos]; exact half_lt_self hδ)
  have hw₀_spec : μ * Complex.exp (-s * (t₀ : ℂ)) ∈ spectrum ℂ C :=
    ContinuousLinearMap.approximatePointSpectrum_subset_spectrum C
      (mul_exp_mem_approximatePointSpectrum_of_hasEigenvalue
        hφ hfix hderiv hs_lim hs_re hμ_eig ht₀_pos.le)
  have hw₀_sing : μ * Complex.exp (-s * (t₀ : ℂ)) ∈
      PaperLib.ContinuousLinearMap.fredholmSingularSet U T :=
    ⟨hWU hw₀_W, mt (bijective_sub_iff_notMem_spectrum C _).mp (not_not.mpr hw₀_spec)⟩
  have hw₀_eq_μ : μ * Complex.exp (-s * (t₀ : ℂ)) = μ :=
    Set.mem_singleton_iff.mp (hWS ▸ ⟨hw₀_W, hw₀_sing⟩)
  have hμ_ne0 : μ ≠ 0 := fun h0 ↦ hμ_not (Or.inr (mem_singleton_iff.mpr h0))
  have hexp_eq1 : Complex.exp (-s * (t₀ : ℂ)) = 1 :=
    mul_left_cancel₀ hμ_ne0 (hw₀_eq_μ.trans (mul_one μ).symm)
  have hexp_norm_lt1 : ‖Complex.exp (-s * (t₀ : ℂ))‖ < 1 := by
    rw [Complex.norm_exp, show (-s * (t₀ : ℂ)).re = -s.re * t₀ by simp [Complex.mul_re],
      Real.exp_lt_one_iff]
    nlinarith
  rw [hexp_eq1, norm_one] at hexp_norm_lt1
  exact lt_irrefl 1 hexp_norm_lt1

end BourdonParabolicSpectrum

/-! ### Section 2: Boundary-Jet, Scalar-Multiple, and Linear-Fractional Consequences -/

section Consequences

private instance nontrivial_hardySpace : Nontrivial HardySpace :=
  ⟨⟨hardyBasis 0, 0, fun h ↦ by
    have hn := hardyBasis.orthonormal.1 0
    rw [h, norm_zero] at hn
    exact zero_ne_one hn⟩⟩

private lemma one_mem_closure_ball : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
  rw [closure_ball (0 : ℂ) one_ne_zero]
  simp

/-- **`C^2`-at-`1` specialization of Bourdon's parabolic spectrum theorem**: if `φ` is an
essentially linear fractional self-map of `Metric.ball (0 : ℂ) 1` that is `C^2` at `1` with
`φ 1 = 1`, `deriv φ 1 = 1`, and `0 < (iteratedDeriv 2 φ 1).re`, then both `spectrum ℂ` and
`essentialSpectrum ℂ` of `C_φ` equal `{e^{-φ''(1) t} : t ≥ 0} ∪ {0}`. -/
theorem bourdon_parabolic_contDiffAt_spectrum
    {φ : ℂ → ℂ} (hφ : PaperLib.Complex.IsEssentiallyLinearFractional φ)
    (hc : ContDiffAt ℂ 2 φ 1) (hfix : φ 1 = 1) (hderiv : deriv φ 1 = 1)
    (hs_re : 0 < (iteratedDeriv 2 φ 1).re) :
    spectrum ℂ (compositionOp φ hφ.differentiableOn hφ.mapsTo) =
        {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-(iteratedDeriv 2 φ 1) * (t : ℂ))} ∪ {0} ∧
      (compositionOp φ hφ.differentiableOn hφ.mapsTo).essentialSpectrum ℂ =
        {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-(iteratedDeriv 2 φ 1) * (t : ℂ))} ∪ {0} := by
  have hc2 : ContDiffAt ℂ (2 : ℕ) φ 1 := hc
  have hup2 := PaperLib.Complex.hasContinuousDerivUpTo_iff.mp
    (PaperLib.Complex.HasContinuousDerivUpTo.of_contDiffAt hφ.differentiableOn hc2)
  have hfix_lim : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1) := by
    have ht := (hup2 0 (by omega)).tendsto_boundaryIteratedDeriv one_mem_closure_ball
    rwa [iteratedDeriv_zero,
      PaperLib.Complex.boundaryIteratedDeriv_zero_of_contDiffAt hc2 one_mem_closure_ball,
      hfix] at ht
  have hderiv_lim : Tendsto (deriv φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1) := by
    have ht := (hup2 1 (by omega)).tendsto_boundaryIteratedDeriv one_mem_closure_ball
    rwa [iteratedDeriv_one,
      PaperLib.Complex.boundaryIteratedDeriv_one_of_contDiffAt hc2 one_mem_closure_ball (by omega),
      hderiv] at ht
  have hs_lim : Tendsto (iteratedDeriv 2 φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 (iteratedDeriv 2 φ 1)) := by
    have ht := (hup2 2 le_rfl).tendsto_boundaryIteratedDeriv one_mem_closure_ball
    rwa [PaperLib.Complex.boundaryIteratedDeriv_two_of_contDiffAt hc2
      one_mem_closure_ball le_rfl] at ht
  exact bourdon_parabolic_essentiallyLinearFractional_spectrum hφ hfix_lim hderiv_lim hs_lim hs_re

/-- **Scalar-multiple spectrum for parabolic essentially linear fractional symbols**: for every
scalar `c : ℂ` (including `c = 0`), under the hypotheses of
`bourdon_parabolic_essentiallyLinearFractional_spectrum`, the spectrum of `c • C_φ` equals
`{c * e^{-s t} : t ≥ 0} ∪ {0}`. -/
theorem bourdon_parabolic_smul_spectrum
    {φ : ℂ → ℂ} (hφ : PaperLib.Complex.IsEssentiallyLinearFractional φ)
    (hfix : Filter.Tendsto φ (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Filter.Tendsto (deriv φ) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 1))
    {s : ℂ} (hs_lim : Filter.Tendsto (iteratedDeriv 2 φ) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 s))
    (hs_re : 0 < s.re) (c : ℂ) :
    spectrum ℂ (c • compositionOp φ hφ.differentiableOn hφ.mapsTo) =
      {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = c * Complex.exp (-s * (t : ℂ))} ∪ {0} := by
  have hspec := (bourdon_parabolic_essentiallyLinearFractional_spectrum
    hφ hfix hderiv hs_lim hs_re).1
  rw [spectrum.smul_eq_smul c _ (spectrum.nonempty _), hspec]
  ext w
  simp only [Set.mem_smul_set, smul_eq_mul, mem_union, Set.mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨u, ⟨t, ht, rfl⟩ | rfl, rfl⟩
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr (mul_zero c)
  · rintro (⟨t, ht, rfl⟩ | rfl)
    · exact ⟨Complex.exp (-s * (t : ℂ)), Or.inl ⟨t, ht, rfl⟩, rfl⟩
    · exact ⟨0, Or.inr rfl, mul_zero c⟩

/-- **Coincidence of essential spectrum and spectrum** for parabolic essentially linear fractional
composition operators fixing `1`. -/
theorem bourdon_parabolic_essentialSpectrum_eq_spectrum
    {φ : ℂ → ℂ} (hφ : PaperLib.Complex.IsEssentiallyLinearFractional φ)
    (hfix : Filter.Tendsto φ (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 1))
    (hderiv : Filter.Tendsto (deriv φ) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 1))
    {s : ℂ} (hs_lim : Filter.Tendsto (iteratedDeriv 2 φ) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 s))
    (hs_re : 0 < s.re) :
    (compositionOp φ hφ.differentiableOn hφ.mapsTo).essentialSpectrum ℂ =
      spectrum ℂ (compositionOp φ hφ.differentiableOn hφ.mapsTo) := by
  have h := bourdon_parabolic_essentiallyLinearFractional_spectrum hφ hfix hderiv hs_lim hs_re
  exact h.2.trans h.1.symm

/-- **Spectrum and essential spectrum of the canonical parabolic linear-fractional model**
`PaperLib.Complex.parabolicLinFrac s` (`0 < s.re`). -/
theorem bourdon_parabolic_parabolicLinFrac_spectrum {s : ℂ} (hs : 0 < s.re) :
    spectrum ℂ (compositionOp (PaperLib.Complex.parabolicLinFrac s)
        (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs).differentiableOn
        (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs).mapsTo) =
        {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0} ∧
      (compositionOp (PaperLib.Complex.parabolicLinFrac s)
        (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs).differentiableOn
        (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac
          hs).mapsTo).essentialSpectrum ℂ =
        {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0} := by
  have hc : ContDiffAt ℂ 2 (PaperLib.Complex.parabolicLinFrac s) 1 := by
    have hfun : PaperLib.Complex.parabolicLinFrac s =
        fun z ↦ (s + (2 - s) * z) / ((s + 2) - s * z) := by
      ext z; exact PaperLib.Complex.parabolicLinFrac_def s z
    rw [hfun]
    exact (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).div
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
      (by rw [show (s + 2) - s * (1 : ℂ) = 2 by ring]; exact two_ne_zero)
  have h := bourdon_parabolic_contDiffAt_spectrum
    (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs) hc
    (PaperLib.Complex.parabolicLinFrac_one s) (PaperLib.Complex.deriv_parabolicLinFrac_one s)
    (by rw [PaperLib.Complex.iteratedDeriv_two_parabolicLinFrac_one]; exact hs)
  rwa [PaperLib.Complex.iteratedDeriv_two_parabolicLinFrac_one] at h

end Consequences

/-! ### Section 3: Explicit Eigenfunctions and Hyperbolic Hypothesis Sharpness -/

section EigenfunctionsAndSharpness

private lemma ext_diskFunction {x y : HardySpace}
    (h : ∀ z ∈ ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  rw [← sub_eq_zero, ← (x - y).eqOn_diskFunction_zero_iff]
  intro z hz
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_add_neg, diskFunction_add _ _ hz_norm, ← neg_one_smul ℂ y, diskFunction_smul,
    neg_one_mul, ← sub_eq_add_neg, Pi.zero_apply, h z hz, sub_self]

private lemma mem_spectrum_of_hasEigenvalue {T : HardySpace →L[ℂ] HardySpace} {μ : ℂ}
    (h : Module.End.HasEigenvalue T.toLinearMap μ) : μ ∈ spectrum ℂ T := by
  obtain ⟨v, hv_eig, hv_ne⟩ := h.exists_hasEigenvector
  have hv_eq : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv_eig
  rw [spectrum.mem_iff]
  rintro ⟨u, hu_eq⟩
  have happ : (algebraMap ℂ (HardySpace →L[ℂ] HardySpace) μ - T) v = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self, hv_eq, sub_self]
  have hinv := DFunLike.congr_fun u.inv_mul v
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    hu_eq, happ, map_zero] at hinv
  exact hv_ne hinv.symm

private lemma isBoundedHolomorphicOn_parabolicEigenFun {t : ℝ} (ht : 0 ≤ t) :
    Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
      (fun z : ℂ ↦ Complex.exp (-(t : ℂ) * ((1 + z) / (1 - z)))) := by
  rw [Complex.isBoundedHolomorphicOn_iff]
  have h1z_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz h0 ↦
    (mem_ball_zero_iff.mp hz).ne (by rw [← sub_eq_zero.mp h0, norm_one])
  have hdiff : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp (-(t : ℂ) * ((1 + z) / (1 - z)))) (ball (0 : ℂ) 1) :=
    ((((differentiableOn_const (1 : ℂ)).add differentiableOn_id).div
      ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id) h1z_ne).const_mul
      (-(t : ℂ))).cexp
  refine ⟨hdiff, 1, zero_le_one, fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_pos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr (h1z_ne z hz)
  have hcay_re : 0 ≤ ((1 + z) / (1 - z)).re := by
    rw [Complex.div_re]
    have hnum : (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im = 1 - ‖z‖ ^ 2 := by
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
        zero_add, Complex.sub_im, zero_sub, Complex.sq_norm, Complex.normSq_apply]
      ring
    have h1 : (1 + z).re * (1 - z).re / Complex.normSq (1 - z) +
        (1 + z).im * (1 - z).im / Complex.normSq (1 - z) =
        (1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) := by
      rw [← add_div, hnum]
    rw [h1]
    exact div_nonneg (by nlinarith [norm_nonneg z]) hden_pos.le
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hexp_re : (-(t : ℂ) * ((1 + z) / (1 - z))).re = -t * ((1 + z) / (1 - z)).re := by
    simp [Complex.mul_re]
  rw [hexp_re]
  nlinarith

/-- **Explicit bounded eigenfunctions of `PaperLib.Complex.parabolicLinFrac`**: for every `s : ℂ`
with `0 < s.re` and every `t ≥ 0`, `e^{-s t}` is an eigenvalue of the composition operator
`C_{parabolicLinFrac s}` on `HardySpace`, witnessed by the bounded holomorphic Cayley exponential
`z ↦ exp(-t * (1 + z) / (1 - z))`. -/
theorem parabolicLinFrac_hasEigenvalue_exp {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 ≤ t) :
    Module.End.HasEigenvalue
      (compositionOp (PaperLib.Complex.parabolicLinFrac s)
        (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs).differentiableOn
        (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs).mapsTo).toLinearMap
      (Complex.exp (-s * (t : ℂ))) := by
  let e_t : ℂ → ℂ := fun z ↦ Complex.exp (-(t : ℂ) * ((1 + z) / (1 - z)))
  have he_bh : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) e_t :=
    isBoundedHolomorphicOn_parabolicEigenFun ht
  let v_t : HardySpace := analyticToeplitz e_t he_bh (hardyBasis 0)
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hv_ne : v_t ≠ 0 := fun hv0 ↦ by
    have hev := congrArg (fun v : HardySpace ↦ v.diskFunction 0) hv0
    rw [diskFunction_analyticToeplitz he_bh (hardyBasis 0) h0_mem, diskFunction_hardyBasis,
      pow_zero, mul_one, diskFunction_zero] at hev
    exact Complex.exp_ne_zero _ hev
  have hact : compositionOp (PaperLib.Complex.parabolicLinFrac s)
      (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs).differentiableOn
      (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs).mapsTo v_t =
      Complex.exp (-s * (t : ℂ)) • v_t := by
    refine ext_diskFunction fun z hz ↦ ?_
    have hw : PaperLib.Complex.parabolicLinFrac s z ∈ ball (0 : ℂ) 1 :=
      (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs).mapsTo hz
    rw [diskFunction_compositionOp _ _ v_t hz, diskFunction_smul,
      diskFunction_analyticToeplitz he_bh (hardyBasis 0) hw,
      diskFunction_analyticToeplitz he_bh (hardyBasis 0) hz,
      diskFunction_hardyBasis, diskFunction_hardyBasis, pow_zero, pow_zero, mul_one, mul_one]
    dsimp only [e_t]
    rw [PaperLib.Complex.cayley_parabolicLinFrac hs hz,
      show -(t : ℂ) * ((1 + z) / (1 - z) + s) =
        (-s * (t : ℂ)) + (-(t : ℂ) * ((1 + z) / (1 - z))) by ring,
      Complex.exp_add]
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hact, hv_ne⟩

/-- **Spiral spectral containment for `PaperLib.Complex.parabolicLinFrac`**: for every `s : ℂ` with
`0 < s.re`, the closed logarithmic spiral `{e^{-s t} : t ≥ 0} ∪ {0}` is contained in
`spectrum ℂ C_{parabolicLinFrac s}`. -/
theorem parabolicLinFrac_spiral_subset_spectrum {s : ℂ} (hs : 0 < s.re) :
    {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-s * (t : ℂ))} ∪ {0} ⊆
      spectrum ℂ (compositionOp (PaperLib.Complex.parabolicLinFrac s)
        (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs).differentiableOn
        (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs).mapsTo) := by
  set T := compositionOp (PaperLib.Complex.parabolicLinFrac s)
    (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs).differentiableOn
    (PaperLib.Complex.isEssentiallyLinearFractional_parabolicLinFrac hs).mapsTo
  rintro w (⟨t, ht, rfl⟩ | rfl)
  · exact mem_spectrum_of_hasEigenvalue (parabolicLinFrac_hasEigenvalue_exp hs ht)
  · have hlim : Tendsto (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : (fun t : ℝ ↦ ‖Complex.exp (-s * (t : ℂ))‖) =
          fun t : ℝ ↦ Real.exp (-s.re * t) := by
        ext t
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.mul_re]
      rw [hre]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
    refine (spectrum.isClosed T).mem_of_tendsto hlim ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact mem_spectrum_of_hasEigenvalue (parabolicLinFrac_hasEigenvalue_exp hs ht)

private lemma two_sub_div_one_sub_mem_slitPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (2 - z) / (1 - z) ∈ Complex.slitPlane := by
  have hz_re : z.re < 1 := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, Complex.one_re] at hz_re; linarith
  have hdecomp : (2 - z) / (1 - z) = 1 + (1 - z)⁻¹ := by field_simp [h1z]; ring
  rw [Complex.mem_slitPlane_iff]
  left
  rw [hdecomp, Complex.add_re, Complex.one_re, Complex.inv_re, Complex.sub_re, Complex.one_re]
  have hpos : 0 < (1 - z.re) / Complex.normSq (1 - z) :=
    div_pos (by linarith) (Complex.normSq_pos.mpr h1z)
  linarith

private lemma isBoundedHolomorphicOn_hyperbolicEigenFun :
    Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
      (fun z : ℂ ↦ Complex.exp ((Complex.I * Real.pi / Real.log 2) *
        Complex.log ((2 - z) / (1 - z)))) := by
  rw [Complex.isBoundedHolomorphicOn_iff]
  set α : ℂ := Complex.I * Real.pi / Real.log 2
  have h1z : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz h0 ↦
    (mem_ball_zero_iff.mp hz).ne (by rw [← sub_eq_zero.mp h0, norm_one])
  have hdiff : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp (α * Complex.log ((2 - z) / (1 - z)))) (ball (0 : ℂ) 1) := by
    intro z hz
    have hrat : DifferentiableAt ℂ (fun w : ℂ ↦ (2 - w) / (1 - w)) z :=
      ((differentiableAt_const (2 : ℂ)).sub differentiableAt_id).div
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) (h1z z hz)
    exact ((hrat.clog (two_sub_div_one_sub_mem_slitPlane hz)).const_mul
      α).cexp.differentiableWithinAt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_nonneg : 0 ≤ Real.pi / Real.log 2 := div_nonneg Real.pi_pos.le hlog2_pos.le
  refine ⟨hdiff, Real.exp ((Real.pi / Real.log 2) * Real.pi), (Real.exp_pos _).le, fun z _ ↦ ?_⟩
  rw [Complex.norm_exp, Real.exp_le_exp]
  have hα_eq : α = ((Real.pi / Real.log 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [α]
    rw [Complex.ofReal_div]
    ring
  have hre : (α * Complex.log ((2 - z) / (1 - z))).re =
      -(Real.pi / Real.log 2) * Complex.arg ((2 - z) / (1 - z)) := by
    rw [hα_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.log_im]
    ring
  rw [hre]
  have harg : -(Complex.arg ((2 - z) / (1 - z))) ≤ Real.pi :=
    (neg_le_abs _).trans (Complex.abs_arg_le_pi _)
  nlinarith

/-- **Hyperbolic eigenvalue witness**: for the essentially linear fractional self-map
`φ z = 2 / (3 - z)` (which has `deriv φ 1 = 1 / 2 ≠ 1`), `-1` is an eigenvalue of `C_φ` on
`HardySpace`. -/
theorem two_div_three_sub_hasEigenvalue_neg_one :
    Module.End.HasEigenvalue
      (compositionOp (fun z : ℂ ↦ (2 : ℂ) / (3 - z))
        PaperLib.Complex.isEssentiallyLinearFractional_two_div_three_sub.differentiableOn
        PaperLib.Complex.isEssentiallyLinearFractional_two_div_three_sub.mapsTo).toLinearMap
      (-1 : ℂ) := by
  set φ : ℂ → ℂ := fun z ↦ (2 : ℂ) / (3 - z)
  set α : ℂ := Complex.I * Real.pi / Real.log 2
  let g : ℂ → ℂ := fun z ↦ Complex.exp (α * Complex.log ((2 - z) / (1 - z)))
  have hg_bh : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g :=
    isBoundedHolomorphicOn_hyperbolicEigenFun
  let u : HardySpace := analyticToeplitz g hg_bh (hardyBasis 0)
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hev := congrArg (fun v : HardySpace ↦ v.diskFunction 0) hu0
    rw [diskFunction_analyticToeplitz hg_bh (hardyBasis 0) h0_mem, diskFunction_hardyBasis,
      pow_zero, mul_one, diskFunction_zero] at hev
    exact Complex.exp_ne_zero _ hev
  have hlog2_ne : ((Real.log 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  have hg_feq : ∀ z ∈ ball (0 : ℂ) 1, g (φ z) = -g z := fun z hz ↦ by
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h3z : (3 : ℂ) - z ≠ 0 := fun h0 ↦ by
      rw [← sub_eq_zero.mp h0] at hz_norm; norm_num at hz_norm
    have hnum : 2 - φ z = 2 * (2 - z) / (3 - z) := by dsimp only [φ]; field_simp [h3z]; ring
    have hden : 1 - φ z = (1 - z) / (3 - z) := by dsimp only [φ]; field_simp [h3z]; ring
    have hrat : (2 - φ z) / (1 - φ z) = ((2 : ℝ) : ℂ) * ((2 - z) / (1 - z)) := by
      rw [hnum, hden, div_div_div_cancel_right₀ h3z, Complex.ofReal_ofNat, mul_div_assoc]
    have hw_ne : (2 - z) / (1 - z) ≠ 0 :=
      Complex.slitPlane_ne_zero (two_sub_div_one_sub_mem_slitPlane hz)
    dsimp only [g]
    rw [hrat, Complex.log_ofReal_mul two_pos hw_ne, mul_add,
      show α * ((Real.log 2 : ℝ) : ℂ) = ↑Real.pi * Complex.I by
        dsimp only [α]; rw [div_mul_cancel₀ _ hlog2_ne, mul_comm],
      Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  have hact : compositionOp φ
      PaperLib.Complex.isEssentiallyLinearFractional_two_div_three_sub.differentiableOn
      PaperLib.Complex.isEssentiallyLinearFractional_two_div_three_sub.mapsTo u = (-1 : ℂ) • u := by
    refine ext_diskFunction fun z hz ↦ ?_
    have hw : φ z ∈ ball (0 : ℂ) 1 :=
      PaperLib.Complex.isEssentiallyLinearFractional_two_div_three_sub.mapsTo hz
    rw [diskFunction_compositionOp _ _ u hz, diskFunction_smul,
      diskFunction_analyticToeplitz hg_bh (hardyBasis 0) hw,
      diskFunction_analyticToeplitz hg_bh (hardyBasis 0) hz,
      diskFunction_hardyBasis, diskFunction_hardyBasis, pow_zero, pow_zero, mul_one, mul_one,
      hg_feq z hz, neg_one_mul]
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hact, hu_ne⟩

/-- **Spectral membership `-1 ∈ spectrum ℂ C_{2 / (3 - z)}`**. -/
theorem neg_one_mem_spectrum_two_div_three_sub :
    (-1 : ℂ) ∈ spectrum ℂ (compositionOp (fun z : ℂ ↦ (2 : ℂ) / (3 - z))
      PaperLib.Complex.isEssentiallyLinearFractional_two_div_three_sub.differentiableOn
      PaperLib.Complex.isEssentiallyLinearFractional_two_div_three_sub.mapsTo) :=
  mem_spectrum_of_hasEigenvalue two_div_three_sub_hasEigenvalue_neg_one

/-- **Hypothesis-sharpness counterexample**: for the hyperbolic essentially linear fractional symbol
`φ z = 2 / (3 - z)` (with `φ 1 = 1` and `s = iteratedDeriv 2 φ 1 = 1 / 2`, dropping only
`deriv φ → 1`), `spectrum ℂ C_φ` is NOT equal to the parabolic spiral
`{e^{-(1/2) t} : t ≥ 0} ∪ {0}`. -/
theorem spectrum_two_div_three_sub_ne_spiral :
    spectrum ℂ (compositionOp (fun z : ℂ ↦ (2 : ℂ) / (3 - z))
      PaperLib.Complex.isEssentiallyLinearFractional_two_div_three_sub.differentiableOn
      PaperLib.Complex.isEssentiallyLinearFractional_two_div_three_sub.mapsTo) ≠
      {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))} ∪ {0} := by
  intro heq
  have hm1 : (-1 : ℂ) ∈
      {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))} ∪ {0} :=
    heq ▸ neg_one_mem_spectrum_two_div_three_sub
  rcases hm1 with ⟨t, _, ht_eq⟩ | hm0
  · have hcast : -(1 / 2 : ℂ) * (t : ℂ) = ((-t / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_exp] at ht_eq
    have hre := congrArg Complex.re ht_eq
    simp only [Complex.neg_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith [Real.exp_pos (-t / 2)]
  · rw [mem_singleton_iff] at hm0
    norm_num at hm0

/-- **Complete hypothesis-sharpness package for `deriv φ → 1` in Bourdon's parabolic spectrum
theorem**: `φ z = 2 / (3 - z)` is essentially linear fractional, satisfies `φ z → 1` and
`iteratedDeriv 2 φ z → 1 / 2` (`0 < (1 / 2 : ℂ).re`) along `𝓝[ball 0 1] 1`, has
`deriv φ z → 1 / 2 ≠ 1`, and violates the parabolic spiral formula. -/
theorem two_div_three_sub_tendsto_and_spectrum_ne_spiral :
    let φ : ℂ → ℂ := fun z ↦ (2 : ℂ) / (3 - z)
    PaperLib.Complex.IsEssentiallyLinearFractional φ ∧
      Filter.Tendsto φ (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 1) ∧
      Filter.Tendsto (deriv φ) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 (1 / 2 : ℂ)) ∧
      Filter.Tendsto (iteratedDeriv 2 φ) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 (1 / 2 : ℂ)) ∧
      0 < (1 / 2 : ℂ).re ∧
      spectrum ℂ (compositionOp φ
        PaperLib.Complex.isEssentiallyLinearFractional_two_div_three_sub.differentiableOn
        PaperLib.Complex.isEssentiallyLinearFractional_two_div_three_sub.mapsTo) ≠
        {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))} ∪ {0} := by
  intro φ
  have hφ := PaperLib.Complex.isEssentiallyLinearFractional_two_div_three_sub
  have hc2 : ContDiffAt ℂ (2 : ℕ) φ 1 :=
    contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) (by norm_num)
  have hup2 := PaperLib.Complex.hasContinuousDerivUpTo_iff.mp
    (PaperLib.Complex.HasContinuousDerivUpTo.of_contDiffAt hφ.differentiableOn hc2)
  have hfix : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1) := by
    have ht := (hup2 0 (by omega)).tendsto_boundaryIteratedDeriv one_mem_closure_ball
    rwa [iteratedDeriv_zero,
      PaperLib.Complex.boundaryIteratedDeriv_zero_of_contDiffAt hc2 one_mem_closure_ball,
      show φ 1 = 1 by dsimp [φ]; norm_num] at ht
  have hderiv : Tendsto (deriv φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 (1 / 2 : ℂ)) := by
    have ht := (hup2 1 (by omega)).tendsto_boundaryIteratedDeriv one_mem_closure_ball
    rwa [iteratedDeriv_one,
      PaperLib.Complex.boundaryIteratedDeriv_one_of_contDiffAt hc2 one_mem_closure_ball (by omega),
      PaperLib.Complex.deriv_two_div_three_sub_one] at ht
  have hs_lim : Tendsto (iteratedDeriv 2 φ) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 (1 / 2 : ℂ)) := by
    have ht := (hup2 2 le_rfl).tendsto_boundaryIteratedDeriv one_mem_closure_ball
    rwa [PaperLib.Complex.boundaryIteratedDeriv_two_of_contDiffAt hc2 one_mem_closure_ball le_rfl,
      PaperLib.Complex.iteratedDeriv_two_two_div_three_sub_one] at ht
  exact ⟨hφ, hfix, hderiv, hs_lim, by norm_num, spectrum_two_div_three_sub_ne_spiral⟩

end EigenfunctionsAndSharpness

end PaperLib.HardySpace
