/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LinearCanonicalTransform.BandLimited
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Sampling and Linear Canonical Series for the 1D LCT

This module develops sampling expansions and orthogonal series for functions band-limited with
respect to the one-dimensional linear canonical transform `lct1DLIE A`:

1. **Whittaker–Shannon–Nyquist sampling and smooth low-pass kernel reproduction**: cardinal `sinc`
   expansion for Fourier and LCT band-limited functions (`hasSum_sinc_of_isBandLimited`,
   `tsum_lct_sinc_eq_of_isLCTBandLimited`), general oversampled low-pass kernel reproduction
   (`tsum_lct_lowpass_eq_of_isLCTBandLimited`), and the explicit de la Vallée Poussin type kernel
   `stdLowpassKernel` with `L¹` derivative and compactly supported spectrum.
2. **Linear canonical series (`LCS`) on `L²(Ioc 0 τ)`**: the orthonormal Hilbert basis `lcsBasis`
   on `(0, τ]` for `A 0 1 ≠ 0` and `0 < τ`, series convergence `hasSum_lcs_L2`, and Parseval's
   identity `tsum_norm_sq_lcsCoeff`.
3. **Non-vacuity and sharpness witnesses**: nonzero LCT band-limited functions for every `Ω > 0`
   (`exists_nonzero_isLCTBandLimited`) and non-membership of the Gaussian
   (`not_isLCTBandLimited_gaussian`).

## Main declarations

* `MeasureTheory.hasSum_sinc_of_isBandLimited`, `MeasureTheory.tsum_sinc_eq_of_isBandLimited`,
  `MeasureTheory.hasSum_lct_sinc_of_isLCTBandLimited`,
  `MeasureTheory.tsum_lct_sinc_eq_of_isLCTBandLimited`
* `MeasureTheory.stdLowpassKernel`, `MeasureTheory.continuous_stdLowpassKernel`,
  `MeasureTheory.integrable_stdLowpassKernel`, `MeasureTheory.tendsto_cocompact_stdLowpassKernel`,
  `MeasureTheory.integrable_deriv_stdLowpassKernel`,
  `MeasureTheory.bochnerFourier_stdLowpassKernel_eq_of_abs_le_pi`,
  `MeasureTheory.bochnerFourier_stdLowpassKernel_eq_zero_of_two_pi_le`,
  `MeasureTheory.hasSum_lct_lowpass_of_isLCTBandLimited`,
  `MeasureTheory.tsum_lct_lowpass_eq_of_isLCTBandLimited`,
  `MeasureTheory.hasSum_lct_stdLowpassKernel`,
  `MeasureTheory.tsum_lct_stdLowpassKernel_eq`
* `MeasureTheory.lcsOmega0`, `MeasureTheory.lcsScale`, `MeasureTheory.lcsBasisFun`,
  `MeasureTheory.lcsCoeff`, `MeasureTheory.star_lctKernel1D`, `MeasureTheory.lcsBasisLp`,
  `MeasureTheory.lcsBasis`, `MeasureTheory.hasSum_lcs_L2`, `MeasureTheory.tsum_lcs_L2`,
  `MeasureTheory.hasSum_norm_sq_lcsCoeff`, `MeasureTheory.tsum_norm_sq_lcsCoeff`
* `MeasureTheory.exists_nonzero_isLCTBandLimited`,
  `MeasureTheory.not_isLCTBandLimited_gaussian`
-/

@[expose] public section

noncomputable section

open Filter Matrix Real Set
open scoped BigOperators Convolution ENNReal FourierTransform InnerProductSpace MatrixGroups
  SchwartzMap Topology

namespace MeasureTheory

/-! ### Private Helpers -/

section PrivateHelpers

private lemma sl2_inv_zero_zero (A : SL(2, ℝ)) : (A⁻¹) 0 0 = A 1 1 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma sl2_inv_zero_one (A : SL(2, ℝ)) : (A⁻¹) 0 1 = -A 0 1 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma sl2_inv_one_one (A : SL(2, ℝ)) : (A⁻¹) 1 1 = A 0 0 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma sl2_one_one_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 = 0) : A 1 1 ≠ 0 := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two, Matrix.SpecialLinearGroup.det_coe]
  rw [hb, zero_mul, sub_zero] at hdet; exact right_ne_zero_of_mul_eq_one hdet

private lemma star_cexp_real_mul_I (r : ℝ) :
    star (Complex.exp ((r : ℂ) * Complex.I)) = Complex.exp ((-r : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; simp

private lemma star_cexp_neg_real_mul_I (r : ℝ) :
    star (Complex.exp (-((r : ℂ) * Complex.I))) = Complex.exp ((r : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp

private lemma memLp_two_restrict_Ioc_of_continuous {a b : ℝ} {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hf.continuousOn
  have : Fact (volume (Ioc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
  exact (memLp_const (max C 0)).mono hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
      (hC x (Ioc_subset_Icc_self hx)).trans ((le_max_left C 0).trans (le_abs_self (max C 0))))

private lemma lp2_norm_sq_eq_setIntegral {s : Set ℝ} (g : Lp ℂ 2 (volume.restrict s)) :
    ‖g‖ ^ 2 = ∫ t in s, ‖g t‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g t))

private lemma sqrt_two_pi_mul_rpow_neg_half :
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) : ℝ) : ℂ) = 1 := by
  exact_mod_cast (show Real.sqrt (2 * Real.pi) * (2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) = 1 by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.two_pi_pos]; norm_num)

private lemma false_of_ae_abs_le (B : ℝ) (hle : ∀ᵐ x : ℝ ∂volume, |x| ≤ B) : False := by
  let R : ℝ := max B 0 + 1
  have hnull : volume (Ioi R) = 0 := by
    refine measure_mono_null (fun x (hx : R < x) ↦ ?_) (ae_iff.mp hle)
    change ¬ |x| ≤ B; rw [abs_of_nonneg (le_trans (by positivity : (0 : ℝ) ≤ R) hx.le)]
    exact not_le_of_gt (lt_of_le_of_lt (by linarith [le_max_left B 0]) hx)
  exact (isOpen_Ioi.measure_pos (volume : Measure ℝ) ⟨R + 1, by simp⟩).ne' hnull

end PrivateHelpers

/-! ### 3. Whittaker–Shannon–Nyquist Sampling and Smooth Low-Pass Reproduction -/

section SamplingAndLowpass

private lemma hasSum_fourierCoeffOn_mul {B : ℝ} (hnegB : -B < B) {u v : ℝ → ℂ}
    (hu : MemLp u 2 (volume.restrict (Ioc (-B) B)))
    (hv : MemLp v 2 (volume.restrict (Ioc (-B) B))) :
    HasSum (fun n : ℤ ↦ star (fourierCoeffOn hnegB u (-n)) * fourierCoeffOn hnegB v (-n))
      ((2 * B : ℂ)⁻¹ * ∫ ξ in Icc (-B) B, star (u ξ) * v ξ) := by
  set L : ℝ := B - -B; have hL_pos : 0 < L := sub_pos.mpr hnegB
  have hL_eq : L = 2 * B := by dsimp [L]; ring
  have hBL : (-B + L : ℝ) = B := by dsimp [L]; ring
  have hfact : Fact (0 < L) := ⟨hL_pos⟩
  have hu' : MemLp u 2 (volume.restrict (Ioc (-B) (-B + L))) := by simpa [hBL] using hu
  have hv' : MemLp v 2 (volume.restrict (Ioc (-B) (-B + L))) := by simpa [hBL] using hv
  have hU : MemLp (AddCircle.liftIoc L (-B) u) 2 AddCircle.haarAddCircle :=
    hu'.memLp_liftIoc.haarAddCircle
  have hV : MemLp (AddCircle.liftIoc L (-B) v) 2 AddCircle.haarAddCircle :=
    hv'.memLp_liftIoc.haarAddCircle
  have hparseval := (fourierBasis (T := L)).hasSum_inner_mul_inner (hU.toLp _) (hV.toLp _)
  have hV_rep : ∀ m : ℤ, ⟪fourierBasis (T := L) m, hV.toLp _⟫_ℂ = fourierCoeffOn hnegB v m :=
    fun m ↦ by
      rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr, fourierCoeff_congr_ae hV.coeFn_toLp,
        fourierCoeff_liftIoc_eq (T := L) (a := -B) v m, fourierCoeffOn_eq_integral,
        fourierCoeffOn_eq_integral, hBL]
  have hU_rep : ∀ m : ℤ,
      ⟪hU.toLp _, fourierBasis (T := L) m⟫_ℂ = star (fourierCoeffOn hnegB u m) := fun m ↦ by
    rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, fourierBasis_repr,
      fourierCoeff_congr_ae hU.coeFn_toLp, Complex.star_def,
      fourierCoeff_liftIoc_eq (T := L) (a := -B) u m, fourierCoeffOn_eq_integral,
      fourierCoeffOn_eq_integral, hBL]
  have dinner : ⟪hU.toLp _, hV.toLp _⟫_ℂ =
      (2 * B : ℂ)⁻¹ * ∫ ξ in Icc (-B) B, star (u ξ) * v ξ := by
    rw [L2.inner_def]
    have hint1 : ∫ x : AddCircle L, inner ℂ ((hU.toLp _ : AddCircle L → ℂ) x)
        ((hV.toLp _ : AddCircle L → ℂ) x) ∂AddCircle.haarAddCircle =
        ∫ x : AddCircle L, AddCircle.liftIoc L (-B) (fun ξ ↦ star (u ξ) * v ξ) x
        ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hU.coeFn_toLp, hV.coeFn_toLp] with x hxU hxV
      rw [hxU, hxV, RCLike.inner_apply']; rfl
    rw [hint1, AddCircle.integral_haarAddCircle, AddCircle.integral_liftIoc_eq_intervalIntegral,
      hBL, intervalIntegral.integral_of_le hnegB.le, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      Complex.real_smul, hL_eq]; simp
  have hsum : HasSum (fun m : ℤ ↦ star (fourierCoeffOn hnegB u m) * fourierCoeffOn hnegB v m)
      ((2 * B : ℂ)⁻¹ * ∫ ξ in Icc (-B) B, star (u ξ) * v ξ) := by
    rw [← dinner]; refine hparseval.congr_fun fun m ↦ ?_; rw [hU_rep m, hV_rep m]
  exact (Equiv.neg ℤ).hasSum_iff.mp (hsum.congr_fun fun m ↦ by simp)

private lemma fourierInv_indicator_Icc_eq {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    𝓕⁻ ((Icc (-a) a).indicator (fun _ ↦ (1 : ℂ))) y =
      ((2 * a * Real.sinc (2 * Real.pi * a * y) : ℝ) : ℂ) := by
  have hboch := bochnerFourierInv_indicator_Icc ha (2 * Real.pi * y)
  rw [bochnerFourierInv_eq_smul_fourierInv, Module.finrank_self ℝ, Complex.real_smul] at hboch
  have hinv2pi : (2 * Real.pi)⁻¹ • (2 * Real.pi * y) = y := by
    rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  rw [hinv2pi] at hboch
  have h2 : Real.sqrt (2 * Real.pi) * Real.sqrt (2 / Real.pi) = 2 := by
    rw [← Real.sqrt_mul Real.two_pi_pos.le,
      show (2 * Real.pi) * (2 / Real.pi) = 2 ^ 2 by field_simp [Real.pi_ne_zero],
      Real.sqrt_sq zero_le_two]
  calc 𝓕⁻ ((Icc (-a) a).indicator (fun _ ↦ (1 : ℂ))) y
      = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((((2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) : ℝ) : ℂ) *
          𝓕⁻ ((Icc (-a) a).indicator (fun _ ↦ (1 : ℂ))) y) := by
        rw [← mul_assoc, sqrt_two_pi_mul_rpow_neg_half, one_mul]
    _ = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ((Real.sqrt (2 / Real.pi) * a * Real.sinc (a * (2 * Real.pi * y)) : ℝ) : ℂ) := by
        rw [hboch]
    _ = ((2 * a * Real.sinc (2 * Real.pi * a * y) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1
        rw [show a * (2 * Real.pi * y) = 2 * Real.pi * a * y by ring,
          ← mul_assoc _ _ (Real.sinc _), ← mul_assoc, h2]

private lemma fourier_indicator_Icc_eq {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    𝓕 ((Icc (-a) a).indicator (fun _ ↦ (1 : ℂ))) y =
      ((2 * a * Real.sinc (2 * Real.pi * a * y) : ℝ) : ℂ) := by
  have hfour : 𝓕 ((Icc (-a) a).indicator (fun _ ↦ (1 : ℂ))) y =
      𝓕⁻ ((Icc (-a) a).indicator (fun _ ↦ (1 : ℂ))) (-y) := by
    rw [Real.fourier_eq', Real.fourierInv_eq']; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring_nf
  rw [hfour, fourierInv_indicator_Icc_eq ha (-y), mul_neg, Real.sinc_neg]

private lemma integral_Icc_cexp_two_pi_I {B : ℝ} (hB : 0 ≤ B) (y : ℝ) :
    ∫ ξ in Icc (-B) B, Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) =
      ((2 * B * Real.sinc (2 * Real.pi * B * y) : ℝ) : ℂ) := by
  have h := fourierInv_indicator_Icc_eq hB y
  rw [Real.fourierInv_eq'] at h; rw [← h, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ Icc (-B) B
  · simp only [Set.indicator_of_mem hξ, smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial]
    congr 1; push_cast; ring
  · simp [hξ]

private lemma hasSum_paleyWiener_lowpass {T B' : ℝ} (hT : 0 < T) (hB' : 0 < B')
    (hB_le : 1 / (2 * T) ≤ B') {f φ Φ : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_pw : IsPaleyWiener (1 / (2 * T)) f) (hΦ_cont : Continuous Φ)
    (hΦ_one : ∀ ξ : ℝ, |ξ| ≤ 1 / (2 * T) → Φ ξ = (T : ℂ))
    (hΦ_inv : ∀ y : ℝ,
      ∫ ξ in Icc (-B') B', Φ ξ * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) =
        φ (y / T))
    (t : ℝ) :
    HasSum
      (fun n : ℤ ↦ ((2 * B' * T : ℝ) : ℂ)⁻¹ * (f (n / (2 * B')) * φ (t / T - n / (2 * B' * T))))
      (f t) := by
  have hnegB' : -B' < B' := by linarith
  have h2B'_ne : (2 * B' : ℝ) ≠ 0 := by linarith
  have h2B'C_ne : (2 * B' : ℂ) ≠ 0 := by exact_mod_cast h2B'_ne
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  set B₀ : ℝ := 1 / (2 * T); have hpw' : IsPaleyWiener B' f := hf_pw.mono hB_le
  set fLp : Lp ℂ 2 (volume : Measure ℝ) := hpw'.memLp_two.toLp f
  set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ fLp : ℝ → ℂ)
  have hfHat_mem : MemLp fHat 2 (volume.restrict (Ioc (-B') B')) :=
    (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ fLp)).restrict (Ioc (-B') B')
  let g_t : ℝ → ℂ := fun ξ ↦
    Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) * star (Φ ξ)
  have hgt_cont : Continuous g_t := by dsimp [g_t]; fun_prop
  have hparseval := hasSum_fourierCoeffOn_mul hnegB'
    (memLp_two_restrict_Ioc_of_continuous hgt_cont) hfHat_mem
  have hv_coeff : ∀ n : ℤ,
      fourierCoeffOn hnegB' fHat (-n) = (2 * B' : ℂ)⁻¹ * f (n / (2 * B')) := fun n ↦ by
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hnegB'.le,
      Measure.restrict_congr_set Ioc_ae_eq_Icc, show B' - -B' = 2 * B' by ring, Complex.real_smul]
    have hint_eq : ∫ ξ in Icc (-B') B',
        fourier (-(-n)) (ξ : AddCircle (2 * B')) • fHat ξ = f (n / (2 * B')) := by
      rw [hpw'.eq_paleyWienerExt_of_continuous hf_cont (n / (2 * B')), Lp.paleyWienerExt_apply]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [neg_neg, smul_eq_mul, fourier_coe_apply]; rw [mul_comm]; congr 2; push_cast; ring
    rw [hint_eq, one_div, Complex.ofReal_inv]; push_cast; rfl
  have hu_coeff : ∀ n : ℤ,
      star (fourierCoeffOn hnegB' g_t (-n)) =
        (2 * B' : ℂ)⁻¹ * φ (t / T - n / (2 * B' * T)) := fun n ↦ by
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hnegB'.le,
      Measure.restrict_congr_set Ioc_ae_eq_Icc, show B' - -B' = 2 * B' by ring, Complex.real_smul]
    have hint_g : ∫ ξ in Icc (-B') B', fourier (-(-n)) (ξ : AddCircle (2 * B')) • g_t ξ =
        ∫ ξ in Icc (-B') B',
          Complex.exp (-2 * Real.pi * Complex.I * ((t - n / (2 * B') : ℝ) : ℂ) * ξ) *
            star (Φ ξ) := by
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [neg_neg, smul_eq_mul, fourier_coe_apply, g_t, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; field_simp [h2B'_ne]; ring
    rw [hint_g, one_div, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.ofReal_inv,
      ← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm]
    have hint_conj : ∫ ξ in Icc (-B') B', Complex.conjCLE
        (Complex.exp (-2 * Real.pi * Complex.I * ((t - n / (2 * B') : ℝ) : ℂ) * ξ) *
          (starRingEnd ℂ) (Φ ξ)) =
        ∫ ξ in Icc (-B') B',
          Φ ξ * Complex.exp (2 * Real.pi * Complex.I * ((t - n / (2 * B') : ℝ) : ℂ) * ξ) := by
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [Complex.conjCLE_apply, map_mul, ← Complex.exp_conj,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [mul_comm (Φ ξ)]; congr 2; simp [Complex.conj_ofReal, map_ofNat]
    rw [hint_conj, hΦ_inv (t - n / (2 * B'))]; push_cast; congr 2; field_simp [hT.ne', h2B'_ne]
  have dinner : ((2 * B' : ℂ)⁻¹ * ∫ ξ in Icc (-B') B', star (g_t ξ) * fHat ξ) =
      (2 * B' : ℂ)⁻¹ * (T : ℂ) * f t := by
    have flp_eq : fLp = hf_pw.memLp_two.toLp f :=
      Lp.ext (hpw'.memLp_two.coeFn_toLp.trans hf_pw.memLp_two.coeFn_toLp.symm)
    have hae_int : (fun ξ : ℝ ↦ star (g_t ξ) * fHat ξ) =ᵐ[volume.restrict (Icc (-B') B')]
        fun ξ : ℝ ↦
          (T : ℂ) * (fHat ξ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))) := by
      have hvan₀ : ∀ᵐ ξ : ℝ ∂volume, B₀ < |ξ| → fHat ξ = 0 := by
        simpa [fHat, flp_eq] using hf_pw.lp_isPaleyWiener
      filter_upwards [ae_restrict_of_ae hvan₀] with ξ hξ
      have hgt_star : star (g_t ξ) =
          Φ ξ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) := by
        change star (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) * star (Φ ξ)) = _
        rw [star_mul, star_star, show -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ) =
          -(((2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          star_cexp_neg_real_mul_I]
        congr 2; push_cast; ring
      rw [hgt_star]; by_cases hle : |ξ| ≤ B₀
      · rw [hΦ_one ξ hle]; ring
      · rw [hξ (lt_of_not_ge hle), mul_zero, zero_mul, mul_zero]
    rw [integral_congr_ae hae_int, integral_const_mul, ← mul_assoc]; congr 1
    dsimp only [fHat, fLp]
    rw [hpw'.eq_paleyWienerExt_of_continuous hf_cont t, Lp.paleyWienerExt_apply]
  have hpref_ne : (2 * B' : ℂ)⁻¹ * (T : ℂ) ≠ 0 := mul_ne_zero (inv_ne_zero h2B'C_ne) hT_ne
  have hscaled := hparseval.mul_left ((2 * B' : ℂ)⁻¹ * (T : ℂ))⁻¹
  have hlim : ((2 * B' : ℂ)⁻¹ * (T : ℂ))⁻¹ *
      ((2 * B' : ℂ)⁻¹ * ∫ ξ in Icc (-B') B', star (g_t ξ) * fHat ξ) = f t := by
    rw [dinner, ← mul_assoc, inv_mul_cancel₀ hpref_ne, one_mul]
  rw [hlim] at hscaled; refine hscaled.congr_fun fun n ↦ ?_
  rw [hu_coeff n, hv_coeff n]; push_cast; field_simp [h2B'C_ne, hT_ne]

/-- **Whittaker–Shannon–Nyquist sampling series** for Fourier band-limited functions: for `0 < T`,
`σ ≤ π / T`, continuous `f`, and `IsBandLimited σ f`, the cardinal `sinc` series converges to
`f t` at every `t : ℝ`. -/
theorem hasSum_sinc_of_isBandLimited {σ T : ℝ} (hT : 0 < T) (hσ : σ ≤ Real.pi / T)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited σ f) (t : ℝ) :
    HasSum (fun n : ℤ ↦ f (n * T) * (Real.sinc (Real.pi * ((t - n * T) / T)) : ℂ)) (f t) := by
  set B : ℝ := 1 / (2 * T); have hB : 0 < B := by positivity
  have hσB : σ / (2 * Real.pi) ≤ B := by
    calc σ / (2 * Real.pi) ≤ (Real.pi / T) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hσ Real.two_pi_pos.le
      _ = B := by dsimp [B]; field_simp [Real.pi_ne_zero, hT.ne']
  have hf_pw : IsPaleyWiener B f := ((isBandLimited_iff_isPaleyWiener σ f).mp hf_bl).mono hσB
  have hinv : ∀ y : ℝ,
      ∫ ξ in Icc (-B) B, (T : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) =
        (Real.sinc (Real.pi * (y / T)) : ℂ) := fun y ↦ by
    rw [integral_const_mul, integral_Icc_cexp_two_pi_I hB.le y, ← Complex.ofReal_mul]
    congr 1; dsimp [B]; field_simp [hT.ne']
  have hsum := hasSum_paleyWiener_lowpass hT hB le_rfl hf_cont hf_pw continuous_const
    (φ := fun z : ℝ ↦ (Real.sinc (Real.pi * z) : ℂ)) (fun _ _ ↦ rfl) hinv t
  refine hsum.congr_fun fun n ↦ ?_
  have h2BT : 2 * B * T = 1 := by dsimp [B]; field_simp [hT.ne']
  have hdiv : (n : ℝ) / (2 * B) = (n : ℝ) * T := by dsimp [B]; field_simp [hT.ne']
  rw [h2BT, hdiv, div_one, Complex.ofReal_one, inv_one, one_mul,
    sub_div, mul_div_cancel_right₀ _ hT.ne']

/-- `tsum` form of the Whittaker–Shannon–Nyquist sampling theorem for Fourier band-limited
functions. -/
theorem tsum_sinc_eq_of_isBandLimited {σ T : ℝ} (hT : 0 < T) (hσ : σ ≤ Real.pi / T)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited σ f) (t : ℝ) :
    ∑' n : ℤ, f (n * T) * (Real.sinc (Real.pi * ((t - n * T) / T)) : ℂ) = f t :=
  (hasSum_sinc_of_isBandLimited hT hσ hf_cont hf_bl t).tsum_eq

/-- **LCT Whittaker–Shannon–Nyquist sampling theorem** (`HasSum` form). -/
theorem hasSum_lct_sinc_of_isLCTBandLimited {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {Ω T : ℝ}
    (hT : 0 < T) (hnyq : Ω * T ≤ Real.pi * |A 0 1|) {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_bl : IsLCTBandLimited A Ω g) (t : ℝ) :
    HasSum
      (fun n : ℤ ↦
        Complex.exp (-(((A 0 0 * t ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) *
          (upChirp A g (n * T) * (Real.sinc (Real.pi * ((t - n * T) / T)) : ℂ)))
      (g t) := by
  have hb_pos : 0 < |A 0 1| := abs_pos.mpr hb
  have hσ : Ω / |A 0 1| ≤ Real.pi / T := (div_le_div_iff₀ hb_pos hT).mpr (by linarith)
  have hup_cont : Continuous (upChirp A g) := (continuous_lctChirp A).mul hg_cont
  have hup_bl : IsBandLimited (Ω / |A 0 1|) (upChirp A g) :=
    (isLCTBandLimited_iff_isBandLimited_upChirp hb Ω g).mp hg_bl
  have hsum := (hasSum_sinc_of_isBandLimited hT hσ hup_cont hup_bl t).mul_left (star (lctChirp A t))
  have htarget : star (lctChirp A t) * upChirp A g t = g t := by
    rw [← downChirp_apply, downChirp_upChirp]
  rw [htarget, star_lctChirp] at hsum; exact hsum

/-- **LCT Whittaker–Shannon–Nyquist sampling theorem** (`tsum` form). -/
theorem tsum_lct_sinc_eq_of_isLCTBandLimited {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {Ω T : ℝ}
    (hT : 0 < T) (hnyq : Ω * T ≤ Real.pi * |A 0 1|) {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_bl : IsLCTBandLimited A Ω g) (t : ℝ) :
    g t =
      Complex.exp (-(((A 0 0 * t ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) *
        ∑' n : ℤ, upChirp A g (n * T) * (Real.sinc (Real.pi * ((t - n * T) / T)) : ℂ) := by
  have hsum := (hasSum_lct_sinc_of_isLCTBandLimited hb hT hnyq hg_cont hg_bl t).tsum_eq
  rw [tsum_mul_left] at hsum; exact hsum.symm

/-! #### Explicit Smooth Low-Pass Kernel `stdLowpassKernel` -/

/-- Explicit smooth oversampled low-pass kernel
`stdLowpassKernel y = (3 / 2) * sinc (3π y / 2) * sinc (π y / 2)`. -/
def stdLowpassKernel (y : ℝ) : ℂ :=
  (((3 / 2 : ℝ) * Real.sinc (3 * Real.pi / 2 * y) * Real.sinc (Real.pi / 2 * y) : ℝ) : ℂ)

theorem stdLowpassKernel_def (y : ℝ) :
    stdLowpassKernel y =
      ((3 / 2 : ℝ) * Real.sinc (3 * Real.pi / 2 * y) * Real.sinc (Real.pi / 2 * y) : ℝ) := rfl

@[simp, grind =]
theorem stdLowpassKernel_apply (y : ℝ) :
    stdLowpassKernel y =
      ((3 / 2 : ℝ) * Real.sinc (3 * Real.pi / 2 * y) * Real.sinc (Real.pi / 2 * y) : ℝ) := rfl

@[fun_prop]
theorem continuous_stdLowpassKernel : Continuous stdLowpassKernel := by
  change Continuous fun y : ℝ ↦
    (((3 / 2 : ℝ) * Real.sinc (3 * Real.pi / 2 * y) * Real.sinc (Real.pi / 2 * y) : ℝ) : ℂ)
  fun_prop

private lemma memLp_two_sinc_mul {c : ℝ} (hc : c ≠ 0) :
    MemLp (fun y : ℝ ↦ Real.sinc (c * y)) 2 volume := by
  rw [memLp_iff]
  have he := eLpNorm_comp_smul_two (E := ℝ) (H := ℝ) Real.continuous_sinc.aestronglyMeasurable hc
  simp only [smul_eq_mul, Module.finrank_self, Nat.cast_one] at he
  rw [he]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top memLp_two_sinc.eLpNorm_lt_top

theorem integrable_stdLowpassKernel : Integrable stdLowpassKernel volume := by
  have h1 := memLp_two_sinc_mul (by positivity : (3 * Real.pi / 2 : ℝ) ≠ 0)
  have h2 := memLp_two_sinc_mul (by positivity : (Real.pi / 2 : ℝ) ≠ 0)
  have hr : Integrable
      (fun y : ℝ ↦ (3 / 2 : ℝ) * Real.sinc (3 * Real.pi / 2 * y) * Real.sinc (Real.pi / 2 * y))
      volume :=
    ((h1.integrable_mul h2).const_mul (3 / 2 : ℝ)).congr
      (.of_forall fun y ↦ by simp only [Pi.mul_apply, mul_assoc, mul_comm (3 / 2 : ℝ)])
  exact hr.ofReal

theorem tendsto_cocompact_stdLowpassKernel : Tendsto stdLowpassKernel (cocompact ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun y : ℝ ↦ (3 / Real.pi) * |y|⁻¹) (cocompact ℝ) (𝓝 0) := by
    simpa [Real.norm_eq_abs] using
      (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℝ))).const_mul (3 / Real.pi)
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with y hy
  have hy0 : y ≠ 0 := by simpa using hy
  have hpi2 : Real.pi / 2 * y ≠ 0 := mul_ne_zero (by positivity) hy0
  rw [stdLowpassKernel_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hs1 : |Real.sinc (3 * Real.pi / 2 * y)| ≤ 1 := Real.abs_sinc_le_one _
  have hs2 : |Real.sinc (Real.pi / 2 * y)| ≤ (Real.pi / 2 * |y|)⁻¹ := by
    rw [Real.sinc_of_ne_zero hpi2, abs_div, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2),
      div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (by positivity)) (Real.abs_sin_le_one _)
  calc (3 / 2 : ℝ) * |Real.sinc (3 * Real.pi / 2 * y)| * |Real.sinc (Real.pi / 2 * y)|
      ≤ (3 / 2 : ℝ) * 1 * (Real.pi / 2 * |y|)⁻¹ := by gcongr
    _ = (3 / Real.pi) * |y|⁻¹ := by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hy0]

private lemma contDiff_sinc : ContDiff ℝ 2 Real.sinc := by
  rw [Real.sinc_eq_dslope]
  exact AnalyticOnNhd.contDiff (fun x _ ↦ (Real.analyticAt_sin (x := x)).dslope 0)

private lemma norm_deriv_stdLowpassReal_of_one_le {y : ℝ} (hy : 1 ≤ |y|) :
    |deriv (fun x : ℝ ↦
        (3 / 2 : ℝ) * Real.sinc (3 * Real.pi / 2 * x) * Real.sinc (Real.pi / 2 * x)) y| ≤
      (8 / Real.pi + 8 / Real.pi ^ 2) * (1 + y ^ 2)⁻¹ := by
  have hy0 : y ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hy)
  let u : ℝ → ℝ := fun x ↦
    (2 / Real.pi ^ 2) * Real.sin (3 * Real.pi / 2 * x) * Real.sin (Real.pi / 2 * x)
  let u' : ℝ → ℝ := fun x ↦
    (3 / Real.pi) * Real.cos (3 * Real.pi / 2 * x) * Real.sin (Real.pi / 2 * x) +
      (1 / Real.pi) * Real.sin (3 * Real.pi / 2 * x) * Real.cos (Real.pi / 2 * x)
  have hu_deriv : HasDerivAt u (u' y) y := by
    have hs1 : HasDerivAt (fun x : ℝ ↦ Real.sin (3 * Real.pi / 2 * x))
        (Real.cos (3 * Real.pi / 2 * y) * (3 * Real.pi / 2)) y :=
      ((Real.hasDerivAt_sin (3 * Real.pi / 2 * y)).comp y
        ((hasDerivAt_id y).const_mul (3 * Real.pi / 2))).congr_deriv (by ring)
    have hs2 : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi / 2 * x))
        (Real.cos (Real.pi / 2 * y) * (Real.pi / 2)) y :=
      ((Real.hasDerivAt_sin (Real.pi / 2 * y)).comp y
        ((hasDerivAt_id y).const_mul (Real.pi / 2))).congr_deriv (by ring)
    refine ((hs1.const_mul (2 / Real.pi ^ 2)).mul hs2).congr_deriv ?_
    dsimp [u']; field_simp [Real.pi_ne_zero]
  have hev : (fun x : ℝ ↦
      (3 / 2 : ℝ) * Real.sinc (3 * Real.pi / 2 * x) * Real.sinc (Real.pi / 2 * x)) =ᶠ[𝓝 y]
      fun x ↦ u x / x ^ 2 := by
    filter_upwards [eventually_ne_nhds hy0] with x hx
    dsimp [u]; rw [Real.sinc_of_ne_zero (mul_ne_zero (by positivity) hx),
      Real.sinc_of_ne_zero (mul_ne_zero (by positivity) hx)]
    field_simp [Real.pi_ne_zero, hx]
  have hderiv_eq : deriv (fun x : ℝ ↦
      (3 / 2 : ℝ) * Real.sinc (3 * Real.pi / 2 * x) * Real.sinc (Real.pi / 2 * x)) y =
      (u' y * y ^ 2 - u y * (2 * y)) / (y ^ 2) ^ 2 :=
    ((hu_deriv.div ((hasDerivAt_pow 2 y).congr_deriv (by ring))
      (pow_ne_zero 2 hy0)).congr_of_eventuallyEq hev).deriv
  have hu_bd : |u y| ≤ 2 / Real.pi ^ 2 := by
    dsimp [u]; rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
    calc (2 / Real.pi ^ 2) * |Real.sin (3 * Real.pi / 2 * y)| * |Real.sin (Real.pi / 2 * y)|
        ≤ (2 / Real.pi ^ 2) * 1 * 1 := by
          gcongr <;> [exact Real.abs_sin_le_one _; exact Real.abs_sin_le_one _]
      _ = 2 / Real.pi ^ 2 := by ring
  have hu'_bd : |u' y| ≤ 4 / Real.pi := by
    dsimp [u']; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 / Real.pi),
      abs_of_pos (by positivity : 0 < 1 / Real.pi)]
    calc (3 / Real.pi) * |Real.cos (3 * Real.pi / 2 * y)| * |Real.sin (Real.pi / 2 * y)| +
          (1 / Real.pi) * |Real.sin (3 * Real.pi / 2 * y)| * |Real.cos (Real.pi / 2 * y)|
        ≤ (3 / Real.pi) * 1 * 1 + (1 / Real.pi) * 1 * 1 := by
          gcongr <;> first | exact Real.abs_sin_le_one _ | exact Real.abs_cos_le_one _
      _ = 4 / Real.pi := by ring
  have hy_sq_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
  have hy_le_sq : |y| ≤ y ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
  have hnum : |u' y * y ^ 2 - u y * (2 * y)| ≤ (4 / Real.pi + 4 / Real.pi ^ 2) * y ^ 2 := by
    calc |u' y * y ^ 2 - u y * (2 * y)| ≤ |u' y * y ^ 2| + |u y * (2 * y)| := abs_sub _ _
      _ = |u' y| * y ^ 2 + |u y| * (2 * |y|) := by
          rw [abs_mul, abs_mul, abs_of_pos hy_sq_pos, abs_mul (2 : ℝ) y,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (4 / Real.pi) * y ^ 2 + (2 / Real.pi ^ 2) * (2 * y ^ 2) := by gcongr
      _ = (4 / Real.pi + 4 / Real.pi ^ 2) * y ^ 2 := by ring
  have hinv_sq : (y ^ 2)⁻¹ ≤ 2 * (1 + y ^ 2)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hy_sq_pos, mul_comm, ← mul_assoc, ← div_eq_mul_inv,
      one_le_div (by positivity)]
    nlinarith [sq_nonneg y]
  rw [hderiv_eq, abs_div, abs_of_pos (pow_pos hy_sq_pos 2)]
  calc |u' y * y ^ 2 - u y * (2 * y)| / (y ^ 2) ^ 2
      ≤ ((4 / Real.pi + 4 / Real.pi ^ 2) * y ^ 2) / (y ^ 2) ^ 2 := by gcongr
    _ = (4 / Real.pi + 4 / Real.pi ^ 2) * (y ^ 2)⁻¹ := by field_simp [hy_sq_pos.ne']
    _ ≤ (4 / Real.pi + 4 / Real.pi ^ 2) * (2 * (1 + y ^ 2)⁻¹) := by gcongr
    _ = (8 / Real.pi + 8 / Real.pi ^ 2) * (1 + y ^ 2)⁻¹ := by ring

theorem integrable_deriv_stdLowpassKernel : Integrable (deriv stdLowpassKernel) volume := by
  let f : ℝ → ℝ := fun x ↦
    (3 / 2 : ℝ) * Real.sinc (3 * Real.pi / 2 * x) * Real.sinc (Real.pi / 2 * x)
  have hcd : ContDiff ℝ 2 f :=
    (contDiff_const.mul (contDiff_sinc.comp (contDiff_const.mul contDiff_id))).mul
      (contDiff_sinc.comp (contDiff_const.mul contDiff_id))
  have hdiff : Differentiable ℝ f := hcd.differentiable (by norm_num)
  have hderiv_eq : ∀ y : ℝ, deriv stdLowpassKernel y = ((deriv f y : ℝ) : ℂ) :=
    fun y ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hdiff y).hasDerivAt).deriv
  have hcont : Continuous (deriv stdLowpassKernel) := by
    rw [funext hderiv_eq]; exact Complex.continuous_ofReal.comp (hcd.continuous_deriv (by norm_num))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) (hcd.continuous_deriv (by norm_num)).continuousOn
  set C₁ : ℝ := 2 * max M 0; set C₂ : ℝ := 8 / Real.pi + 8 / Real.pi ^ 2; set K : ℝ := max C₁ C₂
  have hbd : ∀ y : ℝ, ‖deriv stdLowpassKernel y‖ ≤ K * (1 + y ^ 2)⁻¹ := fun y ↦ by
    rw [hderiv_eq y, Complex.norm_real, Real.norm_eq_abs]
    by_cases hy : |y| ≤ 1
    · have hy_mem : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy
      have hy_sq : y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
      have hinv : 1 ≤ 2 * (1 + y ^ 2)⁻¹ := by
        rw [le_mul_inv_iff₀ (by positivity : 0 < 1 + y ^ 2), one_mul]; linarith
      calc |deriv f y| ≤ max M 0 := (hM y hy_mem).trans (le_max_left M 0)
        _ ≤ max M 0 * (2 * (1 + y ^ 2)⁻¹) := le_mul_of_one_le_right (le_max_right M 0) hinv
        _ = C₁ * (1 + y ^ 2)⁻¹ := by dsimp [C₁]; ring
        _ ≤ K * (1 + y ^ 2)⁻¹ := by gcongr; exact le_max_left C₁ C₂
    · exact (norm_deriv_stdLowpassReal_of_one_le (lt_of_not_ge hy).le).trans
        (by gcongr; exact le_max_right C₁ C₂)
  exact (integrable_inv_one_add_sq.const_mul K).mono' hcont.aestronglyMeasurable (.of_forall hbd)

private def lowpassHatReal (ζ : ℝ) : ℝ :=
  max 0 (min (3 / 4 : ℝ) (ζ + 1 / 4) - max (-3 / 4 : ℝ) (ζ - 1 / 4))

private lemma lowpassHatReal_eq_zero_of_one_le {ζ : ℝ} (hζ : 1 ≤ |ζ|) : lowpassHatReal ζ = 0 := by
  dsimp [lowpassHatReal]; refine max_eq_left (sub_nonpos.mpr ?_)
  rcases le_abs.mp hζ with hpos | hneg
  · exact (min_le_left (3 / 4 : ℝ) (ζ + 1 / 4)).trans
      ((by linarith : (3 / 4 : ℝ) ≤ ζ - 1 / 4).trans (le_max_right _ _))
  · exact (min_le_right (3 / 4 : ℝ) (ζ + 1 / 4)).trans
      ((by linarith : ζ + 1 / 4 ≤ -3 / 4).trans (le_max_left _ _))

private lemma lowpassHatReal_neg (ζ : ℝ) : lowpassHatReal (-ζ) = lowpassHatReal ζ := by
  have h1 : min (3 / 4 : ℝ) (-ζ + 1 / 4) = -max (-3 / 4 : ℝ) (ζ - 1 / 4) := by
    rcases le_total (3 / 4 : ℝ) (-ζ + 1 / 4) with h | h
    · have hm : max (-3 / 4 : ℝ) (ζ - 1 / 4) = -3 / 4 := max_eq_left (by linarith)
      rw [min_eq_left h, hm]; ring
    · have hm : max (-3 / 4 : ℝ) (ζ - 1 / 4) = ζ - 1 / 4 := max_eq_right (by linarith)
      rw [min_eq_right h, hm]; ring
  have h2 : max (-3 / 4 : ℝ) (-ζ - 1 / 4) = -min (3 / 4 : ℝ) (ζ + 1 / 4) := by
    rcases le_total (-3 / 4 : ℝ) (-ζ - 1 / 4) with h | h
    · have hm : min (3 / 4 : ℝ) (ζ + 1 / 4) = ζ + 1 / 4 := min_eq_right (by linarith)
      rw [max_eq_right h, hm]; ring
    · have hm : min (3 / 4 : ℝ) (ζ + 1 / 4) = 3 / 4 := min_eq_left (by linarith)
      rw [max_eq_left h, hm]; ring
  dsimp [lowpassHatReal]; rw [h1, h2, sub_neg_eq_add, neg_add_eq_sub]

private lemma lowpassHatReal_eq_integral (ζ : ℝ) :
    ((lowpassHatReal ζ : ℝ) : ℂ) =
      ∫ η : ℝ, (Icc (-3 / 4 : ℝ) (3 / 4)).indicator (fun _ ↦ (1 : ℂ)) η *
        (Icc (-1 / 4 : ℝ) (1 / 4)).indicator (fun _ ↦ (1 : ℂ)) (ζ - η) := by
  let a : ℝ := max (-3 / 4 : ℝ) (ζ - 1 / 4); let b : ℝ := min (3 / 4 : ℝ) (ζ + 1 / 4)
  have hind : (fun η : ℝ ↦ (Icc (-3 / 4 : ℝ) (3 / 4)).indicator (fun _ ↦ (1 : ℂ)) η *
        (Icc (-1 / 4 : ℝ) (1 / 4)).indicator (fun _ ↦ (1 : ℂ)) (ζ - η)) =
      (Icc a b).indicator (fun _ ↦ (1 : ℂ)) := by
    ext η; by_cases h1 : η ∈ Icc (-3 / 4 : ℝ) (3 / 4)
    · by_cases h2 : ζ - η ∈ Icc (-1 / 4 : ℝ) (1 / 4)
      · have hab : η ∈ Icc a b :=
          ⟨max_le h1.1 (by linarith [h2.2]), le_min h1.2 (by linarith [h2.1])⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hab, mul_one]
      · have hab : η ∉ Icc a b := fun h ↦ by
          have ha1 : ζ - 1 / 4 ≤ η := (le_max_right (-3 / 4 : ℝ) (ζ - 1 / 4)).trans h.1
          have hb1 : η ≤ ζ + 1 / 4 := h.2.trans (min_le_right (3 / 4 : ℝ) (ζ + 1 / 4))
          exact h2 ⟨by linarith, by linarith⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem hab,
          mul_zero]
    · have hab : η ∉ Icc a b := fun h ↦ h1
        ⟨(le_max_left _ _).trans h.1, h.2.trans (min_le_left _ _)⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hab, zero_mul]
  rw [hind, integral_indicator measurableSet_Icc, setIntegral_const, Complex.real_smul, mul_one,
    Real.volume_real_Icc, max_comm]; rfl

private lemma fourier_stdLowpassKernel (ζ : ℝ) :
    𝓕 stdLowpassKernel ζ = ((2 * lowpassHatReal ζ : ℝ) : ℂ) := by
  let u₁ : ℝ → ℂ := (Icc (-3 / 4 : ℝ) (3 / 4)).indicator (fun _ ↦ (1 : ℂ))
  let u₂ : ℝ → ℂ := (Icc (-1 / 4 : ℝ) (1 / 4)).indicator (fun _ ↦ (1 : ℂ))
  have hu₁ : Integrable u₁ volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hu₂ : Integrable u₂ volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  let h : ℝ → ℂ := fun η ↦ ((2 * lowpassHatReal η : ℝ) : ℂ)
  have hh_conv : ∀ η : ℝ, h η = (2 : ℂ) * (u₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₂) η := fun η ↦ by
    dsimp [h]; rw [convolution_def]; simp only [ContinuousLinearMap.mul_apply']
    rw [← lowpassHatReal_eq_integral η, Complex.ofReal_mul]; norm_num
  have hh_cont : Continuous h := by dsimp [h, lowpassHatReal]; fun_prop
  have hh_supp : ∀ η : ℝ, 1 ≤ |η| → h η = 0 := fun η hη ↦ by
    dsimp [h]; rw [lowpassHatReal_eq_zero_of_one_le hη, mul_zero, Complex.ofReal_zero]
  have hh_int : Integrable h volume := by
    have hind : h = (Icc (-1 : ℝ) 1).indicator h := by
      ext η; by_cases hmem : η ∈ Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        exact hh_supp η (lt_of_not_ge (by rwa [mem_Icc, ← abs_le] at hmem)).le
    rw [hind]; exact (hh_cont.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hFh_eq : 𝓕 h = stdLowpassKernel := by
    ext y
    have h2 : 𝓕 h y = 2 * 𝓕 (u₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] u₂) y := by
      rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      dsimp only; rw [hh_conv η]; simp only [smul_eq_mul]; ring
    rw [h2, Real.fourier_mul_convolution_eq hu₁ hu₂ y]
    have ha1 : (-3 / 4 : ℝ) = -(3 / 4 : ℝ) := by norm_num
    have ha2 : (-1 / 4 : ℝ) = -(1 / 4 : ℝ) := by norm_num
    have hs1 : 2 * Real.pi * (3 / 4 : ℝ) * y = 3 * Real.pi / 2 * y := by ring
    have hs2 : 2 * Real.pi * (1 / 4 : ℝ) * y = Real.pi / 2 * y := by ring
    dsimp [u₁, u₂]; rw [ha1, ha2, fourier_indicator_Icc_eq (by norm_num : (0 : ℝ) ≤ 3 / 4),
      fourier_indicator_Icc_eq (by norm_num : (0 : ℝ) ≤ 1 / 4), hs1, hs2,
      ← Complex.ofReal_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul]
    congr 1; ring
  have hinv := hh_cont.fourierInv_fourier_eq hh_int (hFh_eq ▸ integrable_stdLowpassKernel)
  rw [hFh_eq] at hinv
  have hfour : 𝓕 stdLowpassKernel ζ = 𝓕⁻ stdLowpassKernel (-ζ) := by
    rw [Real.fourier_eq', Real.fourierInv_eq']; refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring_nf
  rw [hfour, congrFun hinv (-ζ)]; dsimp [h]; rw [lowpassHatReal_neg]

/-- On `[-π, π]`, the unitary Bochner–Fourier transform of `stdLowpassKernel` equals `(√(2π))⁻¹`. -/
theorem bochnerFourier_stdLowpassKernel_eq_of_abs_le_pi {ξ : ℝ} (hξ : |ξ| ≤ Real.pi) :
    bochnerFourier stdLowpassKernel ξ = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ := by
  rw [bochnerFourier_eq_smul_fourier, Module.finrank_self ℝ, fourier_stdLowpassKernel,
    Complex.real_smul]
  have hsqrt : (((2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ := by
    exact_mod_cast (show (2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) = (Real.sqrt (2 * Real.pi))⁻¹ by
      rw [show (-(1 : ℕ) / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg Real.two_pi_pos.le, Real.sqrt_eq_rpow])
  set ζ : ℝ := (2 * Real.pi)⁻¹ * ξ
  have hζ : |ζ| ≤ 1 / 2 := by
    dsimp [ζ]; rw [abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    calc (2 * Real.pi)⁻¹ * |ξ| ≤ (2 * Real.pi)⁻¹ * Real.pi := by gcongr
      _ = 1 / 2 := by field_simp [Real.pi_ne_zero]
  have hhat : lowpassHatReal ζ = 1 / 2 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hζ; dsimp [lowpassHatReal]
    have hmin : min (3 / 4 : ℝ) (ζ + 1 / 4) = ζ + 1 / 4 := min_eq_right (by linarith)
    have hmax : max (-3 / 4 : ℝ) (ζ - 1 / 4) = ζ - 1 / 4 := max_eq_right (by linarith)
    rw [hmin, hmax, show ζ + 1 / 4 - (ζ - 1 / 4) = 1 / 2 by ring]; norm_num
  rw [hsqrt, smul_eq_mul, hhat]; norm_num

/-- For `2π ≤ |ξ|`, the unitary Bochner–Fourier transform of `stdLowpassKernel` vanishes. -/
theorem bochnerFourier_stdLowpassKernel_eq_zero_of_two_pi_le {ξ : ℝ} (hξ : 2 * Real.pi ≤ |ξ|) :
    bochnerFourier stdLowpassKernel ξ = 0 := by
  rw [bochnerFourier_eq_smul_fourier, Module.finrank_self ℝ, fourier_stdLowpassKernel,
    Complex.real_smul, smul_eq_mul]
  have hζ : 1 ≤ |(2 * Real.pi)⁻¹ * ξ| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    calc (1 : ℝ) = (2 * Real.pi)⁻¹ * (2 * Real.pi) := by field_simp [Real.pi_ne_zero]
      _ ≤ (2 * Real.pi)⁻¹ * |ξ| := by gcongr
  rw [lowpassHatReal_eq_zero_of_one_le hζ, mul_zero, Complex.ofReal_zero, mul_zero]

private lemma fourier_eq_sqrt_two_pi_mul_bochnerFourier (φ : ℝ → ℂ) (ζ : ℝ) :
    𝓕 φ ζ = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * bochnerFourier φ (2 * Real.pi * ζ) := by
  rw [bochnerFourier_eq_smul_fourier, Module.finrank_self ℝ, Complex.real_smul, smul_eq_mul]
  have hinv2pi : (2 * Real.pi)⁻¹ * (2 * Real.pi * ζ) = ζ := by field_simp [Real.pi_ne_zero]
  rw [hinv2pi, ← mul_assoc, sqrt_two_pi_mul_rpow_neg_half, one_mul]

private lemma integral_Icc_scaled_fourier_eq {T B' : ℝ} (hT : 0 < T) (φ : ℝ → ℂ)
    (hsupp : ∀ ξ : ℝ, B' ≤ |ξ| → (T : ℂ) * 𝓕 φ (T * ξ) = 0)
    (hinv : ∀ z : ℝ, 𝓕⁻ (𝓕 φ) z = φ z) (y : ℝ) :
    ∫ ξ in Icc (-B') B',
      ((T : ℂ) * 𝓕 φ (T * ξ)) * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) =
      φ (y / T) := by
  let Φ : ℝ → ℂ := fun ξ ↦ (T : ℂ) * 𝓕 φ (T * ξ)
  have hind : ∫ ξ in Icc (-B') B',
      Φ ξ * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) =
      ∫ ξ : ℝ, Φ ξ * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    by_cases hmem : ξ ∈ Icc (-B') B'
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      have hlt : B' < |ξ| := by rw [mem_Icc, ← abs_le] at hmem; exact lt_of_not_ge hmem
      dsimp [Φ]; rw [hsupp ξ hlt.le, zero_mul]
  have hcov : ∫ ξ : ℝ, Φ ξ * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) =
      ∫ ζ : ℝ, 𝓕 φ ζ * Complex.exp (2 * Real.pi * Complex.I * ((y / T : ℝ) : ℂ) * (ζ : ℂ)) := by
    have hsub := Measure.integral_comp_mul_left
      (fun ζ : ℝ ↦ 𝓕 φ ζ * Complex.exp (2 * Real.pi * Complex.I * ((y / T : ℝ) : ℂ) * (ζ : ℂ))) T
    rw [abs_inv, abs_of_pos hT, Complex.real_smul, Complex.ofReal_inv] at hsub
    have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hlin : (fun ξ : ℝ ↦ Φ ξ * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ))) =
        fun ξ : ℝ ↦ (T : ℂ) * (𝓕 φ (T * ξ) *
          Complex.exp (2 * Real.pi * Complex.I * ((y / T : ℝ) : ℂ) * ((T * ξ : ℝ) : ℂ))) := by
      ext ξ; dsimp [Φ]; rw [mul_assoc]; congr 2; push_cast; field_simp [hT_ne]
    rw [hlin, integral_const_mul, hsub, ← mul_assoc, mul_inv_cancel₀ hT_ne, one_mul]
  have hfourInv : ∫ ζ : ℝ,
      𝓕 φ ζ * Complex.exp (2 * Real.pi * Complex.I * ((y / T : ℝ) : ℂ) * (ζ : ℂ)) =
      𝓕⁻ (𝓕 φ) (y / T) := by
    rw [Real.fourierInv_eq']; refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]; congr 2; push_cast; ring
  exact hind.trans (hcov.trans (hfourInv.trans (hinv (y / T))))

/-- **Smooth oversampled low-pass LCT kernel reproduction** (`HasSum` form). -/
theorem hasSum_lct_lowpass_of_isLCTBandLimited {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {Ω h T : ℝ}
    (hh : 0 < h) (hT : 0 < T) (hnyq : Ω * T ≤ Real.pi * |A 0 1|) {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_bl : IsLCTBandLimited A Ω g)
    {φ : ℝ → ℂ} (hφ_cont : Continuous φ) (hφ_int : Integrable φ volume)
    (hφ_one : ∀ ξ : ℝ, |ξ| ≤ Real.pi →
      bochnerFourier φ ξ = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹)
    (hφ_zero : ∀ ξ : ℝ, Real.pi / h ≤ |ξ| → bochnerFourier φ ξ = 0)
    (t : ℝ) :
    HasSum
      (fun n : ℤ ↦
        (h : ℂ) * Complex.exp (-(((A 0 0 * t ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) *
          (upChirp A g (n * (h * T)) * φ (t / T - n * h)))
      (g t) := by
  have hh_le : h ≤ 1 := by
    by_contra hnot
    have hlt : Real.pi / h < Real.pi := div_lt_self Real.pi_pos (lt_of_not_ge hnot)
    have h0 := hφ_zero Real.pi (by rw [abs_of_pos Real.pi_pos]; exact hlt.le)
    rw [hφ_one Real.pi (by rw [abs_of_pos Real.pi_pos])] at h0
    exact (by exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr Real.two_pi_pos).ne' :
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ ≠ 0) h0
  set T' : ℝ := h * T; have hT' : 0 < T' := mul_pos hh hT
  set B' : ℝ := 1 / (2 * T'); have hB' : 0 < B' := by positivity
  have hb_pos : 0 < |A 0 1| := abs_pos.mpr hb
  have hpw₀ : IsPaleyWiener (1 / (2 * T)) (upChirp A g) := by
    refine ((isLCTBandLimited_iff_isPaleyWiener_upChirp hb Ω g).mp hg_bl).mono ?_
    calc Ω / (2 * Real.pi * |A 0 1|)
        ≤ (Real.pi * |A 0 1| / T) / (2 * Real.pi * |A 0 1|) := by
          gcongr; exact (le_div_iff₀ hT).mpr hnyq
      _ = 1 / (2 * T) := by field_simp [Real.pi_ne_zero, hb_pos.ne', hT.ne']
  have hup_cont : Continuous (upChirp A g) := (continuous_lctChirp A).mul hg_cont
  have hFφ_cont : Continuous (𝓕 φ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      hφ_int
  have hFφ_supp : ∀ ζ : ℝ, (2 * h)⁻¹ ≤ |ζ| → 𝓕 φ ζ = 0 := fun ζ hζ ↦ by
    rw [fourier_eq_sqrt_two_pi_mul_bochnerFourier]
    have harg : Real.pi / h ≤ |2 * Real.pi * ζ| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      calc Real.pi / h = (2 * Real.pi) * (2 * h)⁻¹ := by field_simp [Real.pi_ne_zero, hh.ne']
        _ ≤ (2 * Real.pi) * |ζ| := by gcongr
    rw [hφ_zero _ harg, mul_zero]
  have hFφ_int : Integrable (𝓕 φ) volume := by
    have hind : 𝓕 φ = (Icc (-(2 * h)⁻¹) (2 * h)⁻¹).indicator (𝓕 φ) := by
      ext ζ; by_cases hmem : ζ ∈ Icc (-(2 * h)⁻¹) (2 * h)⁻¹
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        exact hFφ_supp ζ (lt_of_not_ge (by rwa [mem_Icc, ← abs_le] at hmem)).le
    rw [hind]; exact (hFφ_cont.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  let Φ : ℝ → ℂ := fun ξ ↦ (T : ℂ) * 𝓕 φ (T * ξ)
  have hΦ_cont : Continuous Φ := by dsimp [Φ]; fun_prop
  have hΦ_one : ∀ ξ : ℝ, |ξ| ≤ 1 / (2 * T) → Φ ξ = (T : ℂ) := fun ξ hξ ↦ by
    dsimp [Φ]; rw [fourier_eq_sqrt_two_pi_mul_bochnerFourier]
    have harg : |2 * Real.pi * (T * ξ)| ≤ Real.pi := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos, abs_of_pos hT]
      calc 2 * Real.pi * (T * |ξ|) ≤ 2 * Real.pi * (T * (1 / (2 * T))) := by gcongr
        _ = Real.pi := by field_simp [hT.ne']
    rw [hφ_one _ harg]
    have hsqrt_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    rw [mul_inv_cancel₀ hsqrt_ne, mul_one]
  have hΦ_zero : ∀ ξ : ℝ, B' ≤ |ξ| → Φ ξ = 0 := fun ξ hξ ↦ by
    dsimp [Φ]
    have harg : (2 * h)⁻¹ ≤ |T * ξ| := by
      rw [abs_mul, abs_of_pos hT]
      calc (2 * h)⁻¹ = T * B' := by dsimp [B', T']; field_simp [hh.ne', hT.ne']
        _ ≤ T * |ξ| := by gcongr
    rw [hFφ_supp _ harg, mul_zero]
  have hΦ_inv : ∀ y : ℝ,
      ∫ ξ in Icc (-B') B', Φ ξ * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) =
        φ (y / T) :=
    integral_Icc_scaled_fourier_eq hT φ hΦ_zero
      (fun z ↦ congrFun (hφ_cont.fourierInv_fourier_eq hφ_int hFφ_int) z)
  have hB_le : 1 / (2 * T) ≤ B' :=
    one_div_le_one_div_of_le (by positivity) (by dsimp [T']; nlinarith)
  have hsum :=
    (hasSum_paleyWiener_lowpass hT hB' hB_le hup_cont hpw₀ hΦ_cont hΦ_one hΦ_inv t).mul_left
      (star (lctChirp A t))
  have htarget : star (lctChirp A t) * upChirp A g t = g t := by
    rw [← downChirp_apply, downChirp_upChirp]
  rw [htarget, star_lctChirp] at hsum; refine hsum.congr_fun fun n ↦ ?_
  have h1 : (2 * B' * T : ℝ) = h⁻¹ := by dsimp [B', T']; field_simp [hh.ne', hT.ne']
  have h2 : (n : ℝ) / (2 * B') = (n : ℝ) * (h * T) := by
    dsimp [B', T']; field_simp [hh.ne', hT.ne']
  have h3 : (n : ℝ) / (2 * B' * T) = (n : ℝ) * h := by dsimp [B', T']; field_simp [hh.ne', hT.ne']
  rw [h3, h2, h1, Complex.ofReal_inv, inv_inv]; dsimp [T']; ring

/-- **Smooth oversampled low-pass LCT kernel reproduction** (`tsum` form). -/
theorem tsum_lct_lowpass_eq_of_isLCTBandLimited {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {Ω h T : ℝ}
    (hh : 0 < h) (hT : 0 < T) (hnyq : Ω * T ≤ Real.pi * |A 0 1|) {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_bl : IsLCTBandLimited A Ω g)
    {φ : ℝ → ℂ} (hφ_cont : Continuous φ) (hφ_int : Integrable φ volume)
    (hφ_one : ∀ ξ : ℝ, |ξ| ≤ Real.pi →
      bochnerFourier φ ξ = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹)
    (hφ_zero : ∀ ξ : ℝ, Real.pi / h ≤ |ξ| → bochnerFourier φ ξ = 0)
    (t : ℝ) :
    (h : ℂ) * Complex.exp (-(((A 0 0 * t ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) *
      ∑' n : ℤ, upChirp A g (n * (h * T)) * φ (t / T - n * h) = g t := by
  have hsum :=
    (hasSum_lct_lowpass_of_isLCTBandLimited hb hh hT hnyq hg_cont hg_bl hφ_cont hφ_int hφ_one
      hφ_zero t).tsum_eq
  rwa [tsum_mul_left] at hsum

/-- Specialization of smooth oversampled low-pass LCT kernel reproduction to `stdLowpassKernel`
for all oversampling ratios `0 < h ≤ 1 / 2` (`HasSum` form). -/
theorem hasSum_lct_stdLowpassKernel {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {Ω h T : ℝ}
    (hh : 0 < h) (hh_le : h ≤ 1 / 2) (hT : 0 < T) (hnyq : Ω * T ≤ Real.pi * |A 0 1|)
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_bl : IsLCTBandLimited A Ω g) (t : ℝ) :
    HasSum
      (fun n : ℤ ↦
        (h : ℂ) * Complex.exp (-(((A 0 0 * t ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) *
          (upChirp A g (n * (h * T)) * stdLowpassKernel (t / T - n * h)))
      (g t) :=
  hasSum_lct_lowpass_of_isLCTBandLimited hb hh hT hnyq hg_cont hg_bl
    continuous_stdLowpassKernel integrable_stdLowpassKernel
    (fun _ hξ ↦ bochnerFourier_stdLowpassKernel_eq_of_abs_le_pi hξ)
    (fun ξ hξ ↦ bochnerFourier_stdLowpassKernel_eq_zero_of_two_pi_le (by
      calc 2 * Real.pi = Real.pi / (1 / 2) := by ring
        _ ≤ Real.pi / h := div_le_div_of_nonneg_left Real.pi_pos.le hh hh_le
        _ ≤ |ξ| := hξ))
    t

/-- Specialization of smooth oversampled low-pass LCT kernel reproduction to `stdLowpassKernel`
for all oversampling ratios `0 < h ≤ 1 / 2` (`tsum` form). -/
theorem tsum_lct_stdLowpassKernel_eq {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {Ω h T : ℝ}
    (hh : 0 < h) (hh_le : h ≤ 1 / 2) (hT : 0 < T) (hnyq : Ω * T ≤ Real.pi * |A 0 1|)
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_bl : IsLCTBandLimited A Ω g) (t : ℝ) :
    (h : ℂ) * Complex.exp (-(((A 0 0 * t ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) *
      ∑' n : ℤ, upChirp A g (n * (h * T)) * stdLowpassKernel (t / T - n * h) = g t := by
  have hsum := (hasSum_lct_stdLowpassKernel hb hh hh_le hT hnyq hg_cont hg_bl t).tsum_eq
  rwa [tsum_mul_left] at hsum

end SamplingAndLowpass

/-! ### 4. Linear Canonical Series (`LCS`) on `L²(Ioc 0 τ)` -/

section LinearCanonicalSeries

/-- Fundamental angular frequency `ω₀(τ) = 2π / τ` on `(0, τ]`. -/
def lcsOmega0 (τ : ℝ) : ℝ := 2 * Real.pi / τ

theorem lcsOmega0_def (τ : ℝ) : lcsOmega0 τ = 2 * Real.pi / τ := rfl

@[simp, grind =]
theorem lcsOmega0_apply (τ : ℝ) : lcsOmega0 τ = 2 * Real.pi / τ := rfl

/-- Normalization scale `√(ω₀(τ) * |b|)` for the linear canonical series on `(0, τ]`. -/
def lcsScale (b τ : ℝ) : ℝ := Real.sqrt (lcsOmega0 τ * |b|)

theorem lcsScale_def (b τ : ℝ) : lcsScale b τ = Real.sqrt (lcsOmega0 τ * |b|) := rfl

@[simp, grind =]
theorem lcsScale_apply (b τ : ℝ) : lcsScale b τ = Real.sqrt (lcsOmega0 τ * |b|) := rfl

/-- `m`-th Linear Canonical Series basis function on `(0, τ]`. -/
def lcsBasisFun (A : SL(2, ℝ)) (τ : ℝ) (m : ℤ) (t : ℝ) : ℂ :=
  lcsScale (A 0 1) τ * lctKernel1D A⁻¹ (m * lcsOmega0 τ * A 0 1) t

theorem lcsBasisFun_def (A : SL(2, ℝ)) (τ : ℝ) (m : ℤ) (t : ℝ) :
    lcsBasisFun A τ m t = lcsScale (A 0 1) τ * lctKernel1D A⁻¹ (m * lcsOmega0 τ * A 0 1) t := rfl

@[simp, grind =]
theorem lcsBasisFun_apply (A : SL(2, ℝ)) (τ : ℝ) (m : ℤ) (t : ℝ) :
    lcsBasisFun A τ m t = lcsScale (A 0 1) τ * lctKernel1D A⁻¹ (m * lcsOmega0 τ * A 0 1) t := rfl

/-- `m`-th Linear Canonical Series expansion coefficient of `g` on `(0, τ]`. -/
def lcsCoeff (A : SL(2, ℝ)) (τ : ℝ) (g : ℝ → ℂ) (m : ℤ) : ℂ :=
  lcsScale (A 0 1) τ * ∫ t in (0 : ℝ)..τ, g t * lctKernel1D A t (m * lcsOmega0 τ * A 0 1)

theorem lcsCoeff_def (A : SL(2, ℝ)) (τ : ℝ) (g : ℝ → ℂ) (m : ℤ) :
    lcsCoeff A τ g m =
      lcsScale (A 0 1) τ * ∫ t in (0 : ℝ)..τ, g t * lctKernel1D A t (m * lcsOmega0 τ * A 0 1) :=
  rfl

@[simp, grind =]
theorem lcsCoeff_apply (A : SL(2, ℝ)) (τ : ℝ) (g : ℝ → ℂ) (m : ℤ) :
    lcsCoeff A τ g m =
      lcsScale (A 0 1) τ * ∫ t in (0 : ℝ)..τ, g t * lctKernel1D A t (m * lcsOmega0 τ * A 0 1) :=
  rfl

/-- Conjugate symmetry of the 1D LCT kernel: `star (lctKernel1D A x u) = lctKernel1D A⁻¹ u x`
whenever `A 0 1 ≠ 0`. -/
theorem star_lctKernel1D {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (x u : ℝ) :
    star (lctKernel1D A x u) = lctKernel1D A⁻¹ u x := by
  have hb' : (A⁻¹) 0 1 ≠ 0 := by rw [sl2_inv_zero_one]; exact neg_ne_zero.mpr hb
  have hphase : star (lctPhaseFactor (A 0 1)) = lctPhaseFactor ((A⁻¹) 0 1) := by
    rw [lctPhaseFactor_eq_exp_sign hb, lctPhaseFactor_eq_exp_sign hb',
      star_cexp_neg_real_mul_I, sl2_inv_zero_one, Real.sign_neg]
    congr 2; push_cast; ring
  have hnorm : star (lctNormConst (A 0 1)) = lctNormConst ((A⁻¹) 0 1) := by
    rw [lctNormConst_eq hb, lctNormConst_eq hb', star_mul, star_mul, hphase,
      sl2_inv_zero_one, abs_neg]
    simp only [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]; ring
  rw [lctKernel1D_apply, lctKernel1D_apply, star_mul, star_mul, star_mul, hnorm,
    star_cexp_real_mul_I, star_cexp_neg_real_mul_I, star_cexp_real_mul_I,
    sl2_inv_zero_zero, sl2_inv_zero_one, sl2_inv_one_one]
  have h1 : ((-((A 0 0 * x ^ 2 / (2 * A 0 1) : ℝ)) : ℂ) * Complex.I) =
      (((A 0 0 * x ^ 2 / (2 * -A 0 1) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have h2 : (((u * x / A 0 1 : ℝ) : ℂ) * Complex.I) =
      (-(((x * u / -A 0 1 : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
  have h3 : ((-((A 1 1 * u ^ 2 / (2 * A 0 1) : ℝ)) : ℂ) * Complex.I) =
      (((A 1 1 * u ^ 2 / (2 * -A 0 1) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, h2, h3]; ring

@[fun_prop]
private lemma continuous_lctKernel1D_right (A : SL(2, ℝ)) (u : ℝ) :
    Continuous (fun t : ℝ ↦ lctKernel1D A u t) := by simp only [lctKernel1D_def]; fun_prop

@[fun_prop]
theorem continuous_lcsBasisFun (A : SL(2, ℝ)) (τ : ℝ) (m : ℤ) :
    Continuous (lcsBasisFun A τ m) := by
  have h : lcsBasisFun A τ m =
      fun t ↦ lcsScale (A 0 1) τ * lctKernel1D A⁻¹ (m * lcsOmega0 τ * A 0 1) t :=
    funext (lcsBasisFun_def A τ m)
  rw [h]; exact continuous_const.mul (continuous_lctKernel1D_right A⁻¹ _)

theorem memLp_two_lcsBasisFun (A : SL(2, ℝ)) (τ : ℝ) (m : ℤ) :
    MemLp (lcsBasisFun A τ m) 2 (volume.restrict (Ioc 0 τ)) :=
  memLp_two_restrict_Ioc_of_continuous (continuous_lcsBasisFun A τ m)

/-- `m`-th Linear Canonical Series basis vector in `Lp ℂ 2 (volume.restrict (Set.Ioc 0 τ))`. -/
def lcsBasisLp (A : SL(2, ℝ)) (τ : ℝ) (m : ℤ) : Lp ℂ 2 (volume.restrict (Ioc 0 τ)) :=
  (memLp_two_lcsBasisFun A τ m).toLp (lcsBasisFun A τ m)

theorem coeFn_lcsBasisLp (A : SL(2, ℝ)) (τ : ℝ) (m : ℤ) :
    (lcsBasisLp A τ m : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 τ)] lcsBasisFun A τ m :=
  (memLp_two_lcsBasisFun A τ m).coeFn_toLp

private lemma lcsBasisFun_eq_factor (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) (τ : ℝ) (hτ : 0 < τ)
    (m : ℤ) (t : ℝ) :
    lcsBasisFun A τ m t =
      (lcsScale (A 0 1) τ * lctNormConst (-A 0 1) *
        Complex.exp (((A 1 1 * ((m : ℝ) * lcsOmega0 τ * A 0 1) ^ 2 / (2 * -A 0 1) : ℝ) : ℂ) *
          Complex.I)) *
        star (lctChirp A t) * fourier m (t : AddCircle τ) := by
  rw [lcsBasisFun_apply, lctKernel1D_apply, sl2_inv_zero_zero, sl2_inv_zero_one, sl2_inv_one_one,
    star_lctChirp, fourier_coe_apply]
  have h1 : (((A 0 0 * t ^ 2 / (2 * -A 0 1) : ℝ) : ℂ) * Complex.I) =
      (-(((A 0 0 * t ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
  have h2 : (-(((t * ((m : ℝ) * lcsOmega0 τ * A 0 1) / -A 0 1 : ℝ) : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ) / (τ : ℂ) := by
    rw [lcsOmega0_apply]; push_cast; field_simp [hb, hτ.ne']
  rw [h1, h2]; ring

theorem orthonormal_lcsBasisLp (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) (τ : ℝ) (hτ : 0 < τ) :
    Orthonormal ℂ (lcsBasisLp A τ) := by
  have : Fact (0 < τ) := ⟨hτ⟩; rw [orthonormal_iff_ite]; intro m n; rw [L2.inner_def]
  have hint1 : ∫ t in Ioc 0 τ,
      inner ℂ ((lcsBasisLp A τ m : ℝ → ℂ) t) ((lcsBasisLp A τ n : ℝ → ℂ) t) =
      ∫ t in Ioc 0 τ, star (lcsBasisFun A τ m t) * lcsBasisFun A τ n t := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lcsBasisLp A τ m, coeFn_lcsBasisLp A τ n] with t hm hn
    rw [hm, hn, RCLike.inner_apply']; rfl
  rw [hint1]; set c₀ : ℂ := lcsScale (A 0 1) τ * lctNormConst (-A 0 1)
  let α : ℤ → ℂ := fun k ↦
    Complex.exp (((A 1 1 * ((k : ℝ) * lcsOmega0 τ * A 0 1) ^ 2 / (2 * -A 0 1) : ℝ) : ℂ) *
      Complex.I)
  have hpt : ∀ t : ℝ,
      star (lcsBasisFun A τ m t) * lcsBasisFun A τ n t =
        (star c₀ * c₀ * (star (α m) * α n)) *
          (fourier (-m) (t : AddCircle τ) * fourier n (t : AddCircle τ)) := fun t ↦ by
    have hstar2 : ∀ u v : ℂ, star (u * v) = star u * star v := fun _ _ ↦ by
      rw [star_mul, mul_comm]
    have hfneg : star ((fourier m) (t : AddCircle τ)) = (fourier (-m)) (t : AddCircle τ) := by
      rw [congrFun Complex.star_def _, ← _root_.fourier_neg]
    rw [lcsBasisFun_eq_factor A hb τ hτ m t, lcsBasisFun_eq_factor A hb τ hτ n t,
      hstar2, hstar2, star_star, hfneg]
    have hrearr : ∀ x y z w : ℂ,
        (y * lctChirp A t * x) * (z * star (lctChirp A t) * w) =
          (y * z) * (lctChirp A t * star (lctChirp A t)) * (x * w) := fun _ _ _ _ ↦ by ring
    rw [hrearr, lctChirp_mul_star, mul_one, hstar2]; ring
  simp_rw [hpt, integral_const_mul, ← intervalIntegral.integral_of_le hτ.le]
  have hint_fourier : ∫ t in (0 : ℝ)..τ,
      fourier (-m) (t : AddCircle τ) * fourier n (t : AddCircle τ) =
      (τ : ℂ) * ⟪fourierLp (T := τ) 2 m, fourierLp (T := τ) 2 n⟫_ℂ := by
    rw [L2.inner_def]
    have h1 : ∫ x : AddCircle τ, inner ℂ ((fourierLp (T := τ) 2 m : AddCircle τ → ℂ) x)
        ((fourierLp (T := τ) 2 n : AddCircle τ → ℂ) x) ∂AddCircle.haarAddCircle =
        ∫ x : AddCircle τ, fourier (-m) x * fourier n x ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fourierLp (T := τ) 2 m, coeFn_fourierLp (T := τ) 2 n] with x hm hn
      rw [hm, hn, RCLike.inner_apply', ← _root_.fourier_neg]
    rw [h1, AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage τ 0]
    simp only [zero_add, Complex.real_smul, Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr hτ.ne']
  rw [hint_fourier]
  have hc₀_sq : star c₀ * c₀ = (τ : ℂ)⁻¹ := by
    have hnorm_c₀ : ‖c₀‖ ^ 2 = τ⁻¹ := by
      dsimp [c₀, lcsScale, lcsOmega0]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity), norm_lctNormConst (neg_ne_zero.mpr hb), inv_pow,
        Real.sq_sqrt (by positivity), abs_neg]
      field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hb, hτ.ne']
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_c₀,
      Complex.ofReal_inv]
  have horth_f : ⟪fourierLp (T := τ) 2 m, fourierLp (T := τ) 2 n⟫_ℂ =
      if m = n then (1 : ℂ) else (0 : ℂ) :=
    (orthonormal_iff_ite.mp (orthonormal_fourier (T := τ))) m n
  rw [hc₀_sq, horth_f]; split_ifs with hmn
  · subst hmn
    have hα_sq : star (α m) * α m = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
    rw [hα_sq, mul_one, mul_one, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hτ.ne')]
  · simp

theorem orthogonal_lcsBasisLp_eq_bot (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) (τ : ℝ) (hτ : 0 < τ) :
    (Submodule.span ℂ (Set.range (lcsBasisLp A τ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro gLp hgLp
  have horth : ∀ m : ℤ, ⟪lcsBasisLp A τ m, gLp⟫_ℂ = 0 := fun m ↦
    hgLp (lcsBasisLp A τ m) (Submodule.subset_span ⟨m, rfl⟩)
  set c₀ : ℂ := lcsScale (A 0 1) τ * lctNormConst (-A 0 1)
  have hc₀_ne : c₀ ≠ 0 := by
    have hpos : 0 < lcsOmega0 τ * |A 0 1| :=
      mul_pos (div_pos Real.two_pi_pos hτ) (abs_pos.mpr hb)
    have hneg_pos : 0 < 2 * Real.pi * |-A 0 1| :=
      mul_pos Real.two_pi_pos (abs_pos.mpr (neg_ne_zero.mpr hb))
    refine mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne') ?_
    intro h0; have hn := norm_lctNormConst (neg_ne_zero.mpr hb); rw [h0, norm_zero] at hn
    exact absurd hn.symm (inv_ne_zero (Real.sqrt_pos.mpr hneg_pos).ne')
  have hcoeff : ∀ m : ℤ,
      fourierCoeffOn hτ (fun t : ℝ ↦ lctChirp A t * gLp t) m = 0 := fun m ↦ by
    have hm := horth m; rw [L2.inner_def] at hm
    have hint1 : ∫ t in Ioc 0 τ,
        inner ℂ ((lcsBasisLp A τ m : ℝ → ℂ) t) ((gLp : ℝ → ℂ) t) =
        ∫ t in Ioc 0 τ, star (lcsBasisFun A τ m t) * gLp t := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_lcsBasisLp A τ m] with t ht; rw [ht, RCLike.inner_apply']; rfl
    rw [hint1] at hm
    let α : ℂ := Complex.exp (((A 1 1 * ((m : ℝ) * lcsOmega0 τ * A 0 1) ^ 2 /
      (2 * -A 0 1) : ℝ) : ℂ) * Complex.I)
    have hpt : ∀ t : ℝ,
        star (lcsBasisFun A τ m t) * gLp t =
          (star c₀ * star α) * (fourier (-m) (t : AddCircle τ) • (lctChirp A t * gLp t)) :=
      fun t ↦ by
        have hstar2 : ∀ u v : ℂ, star (u * v) = star u * star v := fun _ _ ↦ by
          rw [star_mul, mul_comm]
        have hfneg : star ((fourier m) (t : AddCircle τ)) = (fourier (-m)) (t : AddCircle τ) := by
          rw [congrFun Complex.star_def _, ← _root_.fourier_neg]
        rw [lcsBasisFun_eq_factor A hb τ hτ m t, hstar2, hstar2, star_star, hfneg, hstar2]
        have hrearr : ∀ x y z : ℂ,
            (y * lctChirp A t * x) * z = y * (x • (lctChirp A t * z)) :=
          fun _ _ _ ↦ by rw [smul_eq_mul]; ring
        rw [hrearr]
    simp_rw [hpt, integral_const_mul] at hm
    have hpref : star c₀ * star α ≠ 0 :=
      mul_ne_zero (star_ne_zero.mpr hc₀_ne) (star_ne_zero.mpr (Complex.exp_ne_zero _))
    have hint0 : ∫ t in Ioc 0 τ,
        fourier (-m) (t : AddCircle τ) • (lctChirp A t * gLp t) = 0 :=
      (mul_eq_zero.mp hm).resolve_left hpref
    rw [fourierCoeffOn_eq_integral, sub_zero, intervalIntegral.integral_of_le hτ.le, hint0,
      smul_zero]
  have hmem : MemLp (fun t : ℝ ↦ lctChirp A t * gLp t) 2 (volume.restrict (Ioc 0 τ)) :=
    (Lp.memLp gLp).mono ((continuous_lctChirp A).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable gLp))
      (.of_forall fun t ↦ by rw [norm_mul, norm_lctChirp, one_mul])
  have : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := isFiniteMeasure_restrict.2 (by simp)
  have hae := IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero hτ
    (hmem.integrable one_le_two) hcoeff
  refine Lp.ext ?_
  filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioc 0 τ))] with t ht h0
  rw [h0]; exact (mul_eq_zero.mp ht).resolve_left (lctChirp_ne_zero A t)

theorem span_lcsBasisLp_dense (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) (τ : ℝ) (hτ : 0 < τ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (lcsBasisLp A τ))).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, orthogonal_lcsBasisLp_eq_bot A hb τ hτ,
    Submodule.bot_orthogonal_eq_top]

/-- The Linear Canonical Series (`LCS`) orthonormal Hilbert basis of
`Lp ℂ 2 (volume.restrict (Set.Ioc 0 τ))` for `A 0 1 ≠ 0` and `0 < τ`. -/
def lcsBasis (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) (τ : ℝ) (hτ : 0 < τ) :
    HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Ioc 0 τ))) :=
  HilbertBasis.mk (orthonormal_lcsBasisLp A hb τ hτ) (span_lcsBasisLp_dense A hb τ hτ)

@[simp]
theorem lcsBasis_apply (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) (τ : ℝ) (hτ : 0 < τ) (m : ℤ) :
    lcsBasis A hb τ hτ m = lcsBasisLp A τ m := congrFun (HilbertBasis.coe_mk _ _) m

theorem coeFn_lcsBasis (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) (τ : ℝ) (hτ : 0 < τ) (m : ℤ) :
    (lcsBasis A hb τ hτ m : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 τ)] lcsBasisFun A τ m := by
  rw [lcsBasis_apply]; exact coeFn_lcsBasisLp A τ m

theorem lcsBasis_repr_toLp (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) (τ : ℝ) (hτ : 0 < τ)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Ioc 0 τ))) (m : ℤ) :
    (lcsBasis A hb τ hτ).repr (hg.toLp g) m = lcsCoeff A τ g m := by
  have hb' : (A⁻¹) 0 1 ≠ 0 := by rw [sl2_inv_zero_one]; exact neg_ne_zero.mpr hb
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, lcsCoeff_apply,
    intervalIntegral.integral_of_le hτ.le, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lcsBasis A hb τ hτ m, hg.coeFn_toLp] with t hb_t hg_t
  rw [hb_t, hg_t, RCLike.inner_apply', ← Complex.star_def, lcsBasisFun_apply, star_mul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_lctKernel1D hb', inv_inv]; ring

/-- **Linear Canonical Series `L²` expansion** on `(0, τ]`. -/
theorem hasSum_lcs_L2 (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) (τ : ℝ) (hτ : 0 < τ)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Ioc 0 τ))) :
    HasSum (fun m : ℤ ↦ lcsCoeff A τ g m • lcsBasis A hb τ hτ m) (hg.toLp g) := by
  simpa only [lcsBasis_repr_toLp A hb τ hτ hg] using (lcsBasis A hb τ hτ).hasSum_repr (hg.toLp g)

/-- **Linear Canonical Series `L²` identity** (`tsum` form) on `(0, τ]`. -/
theorem tsum_lcs_L2 (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) (τ : ℝ) (hτ : 0 < τ)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Ioc 0 τ))) :
    ∑' m : ℤ, lcsCoeff A τ g m • lcsBasis A hb τ hτ m = hg.toLp g :=
  (hasSum_lcs_L2 A hb τ hτ hg).tsum_eq

/-- **Parseval's identity** for the Linear Canonical Series (`HasSum` form). -/
theorem hasSum_norm_sq_lcsCoeff (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) (τ : ℝ) (hτ : 0 < τ)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Ioc 0 τ))) :
    HasSum (fun m : ℤ ↦ ‖lcsCoeff A τ g m‖ ^ 2) (∫ t in (0 : ℝ)..τ, ‖g t‖ ^ 2) := by
  have h1 : HasSum (fun m : ℤ ↦ ‖(lcsBasis A hb τ hτ).repr (hg.toLp g) m‖ ^ 2)
      (‖(lcsBasis A hb τ hτ).repr (hg.toLp g)‖ ^ 2) := by
    apply_mod_cast lp.hasSum_norm (by simp) ((lcsBasis A hb τ hτ).repr (hg.toLp g))
  have h2 : ‖(lcsBasis A hb τ hτ).repr (hg.toLp g)‖ ^ 2 = ∫ t in (0 : ℝ)..τ, ‖g t‖ ^ 2 := by
    rw [(lcsBasis A hb τ hτ).repr.norm_map, lp2_norm_sq_eq_setIntegral,
      intervalIntegral.integral_of_le hτ.le]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
  simpa only [lcsBasis_repr_toLp A hb τ hτ hg, h2] using h1

/-- **Parseval's identity** for the Linear Canonical Series (`tsum` form). -/
theorem tsum_norm_sq_lcsCoeff (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) (τ : ℝ) (hτ : 0 < τ)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Ioc 0 τ))) :
    ∑' m : ℤ, ‖lcsCoeff A τ g m‖ ^ 2 = ∫ t in (0 : ℝ)..τ, ‖g t‖ ^ 2 :=
  (hasSum_norm_sq_lcsCoeff A hb τ hτ hg).tsum_eq

end LinearCanonicalSeries

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

/-- **Positive witness**: for every canonical matrix `A : SL(2, ℝ)` and every `Ω > 0`, there exists
a nonzero continuous `(A, Ω)`-LCT-band-limited function `g : ℝ → ℂ`. -/
theorem exists_nonzero_isLCTBandLimited (A : SL(2, ℝ)) {Ω : ℝ} (hΩ : 0 < Ω) :
    ∃ g : ℝ → ℂ, Continuous g ∧ g ≠ 0 ∧ IsLCTBandLimited A Ω g := by
  by_cases hb : A 0 1 = 0
  · set r : ℝ := Ω * |A 1 1|
    have hr : 0 < r := mul_pos hΩ (abs_pos.mpr (sl2_one_one_ne_zero hb))
    let c : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
    let φ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap
      ((c.hasCompactSupport.comp_left Complex.ofReal_zero).mono (fun x hx ↦ hx))
      (Complex.ofRealCLM.contDiff.comp c.contDiff)
    have hφ_apply : ∀ x : ℝ, φ x = (c x : ℂ) := fun _ ↦ rfl
    refine ⟨(φ : ℝ → ℂ), φ.continuous, fun hzero ↦ ?_, φ.memLp 2 volume, ?_⟩
    · have h0 := congrFun hzero 0
      rw [Pi.zero_apply, hφ_apply,
        c.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)),
        Complex.ofReal_one] at h0
      exact one_ne_zero h0
    · have hto : (φ.memLp 2 volume).toLp (φ : ℝ → ℂ) = φ.toLp 2 volume :=
        Lp.ext ((φ.memLp 2 volume).coeFn_toLp.trans (φ.coeFn_toLp 2 volume).symm)
      rw [Lp.isLCTBandLimited_iff, hto, lct1DLIE_toLp]
      filter_upwards [(lct1DSchwartz A φ).coeFn_toLp 2 volume] with u hu hlt
      rw [hu, lct1DSchwartz_apply_of_eq_zero hb, hφ_apply]
      have hnot : A 1 1 * u ∉ Function.support c := by
        intro hmem
        rw [c.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
        have hge : r ≤ |A 1 1 * u| := by
          rw [abs_mul, mul_comm |A 1 1|]; exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)
        linarith
      rw [Function.notMem_support.mp hnot, Complex.ofReal_zero, mul_zero]
  · obtain ⟨f, hf_cont, hf_ne, hf_bl⟩ :=
      exists_nonzero_isPaleyWiener (B := Ω / (2 * Real.pi * |A 0 1|))
        (div_pos hΩ (mul_pos Real.two_pi_pos (abs_pos.mpr hb)))
    refine ⟨downChirp A f, (continuous_star.comp (continuous_lctChirp A)).mul hf_cont, ?_, ?_⟩
    · intro hzero; apply hf_ne
      calc f = upChirp A (downChirp A f) := (upChirp_downChirp A f).symm
        _ = upChirp A 0 := by rw [hzero]
        _ = 0 := by ext t; simp [upChirp_apply]
    · rw [isLCTBandLimited_iff_isPaleyWiener_upChirp hb, upChirp_downChirp]; exact hf_bl

/-- **Negative witness**: the Gaussian `x ↦ exp(-π x²)` does not belong to `IsLCTBandLimited A Ω`
for any `A : SL(2, ℝ)` and any bandwidth `Ω : ℝ`. -/
theorem not_isLCTBandLimited_gaussian (A : SL(2, ℝ)) (Ω : ℝ) :
    ¬ IsLCTBandLimited A Ω (fun x : ℝ ↦ Complex.exp (-(Real.pi * x ^ 2 : ℝ))) := by
  let gSch : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  have hgSch_eq : (gSch : ℝ → ℂ) = fun x : ℝ ↦ Complex.exp (-(Real.pi * x ^ 2 : ℝ)) := by
    ext x; rw [SchwartzMap.gaussian_apply]; congr 2
    exact_mod_cast (by simp [Real.norm_eq_abs, sq_abs, neg_mul] :
      -Real.pi * ‖x‖ ^ 2 = -(Real.pi * x ^ 2))
  by_cases hb : A 0 1 = 0
  · intro hbl; have hlp := hbl.lp_isLCTBandLimited
    have hto : hbl.memLp_two.toLp (fun x : ℝ ↦ Complex.exp (-(Real.pi * x ^ 2 : ℝ))) =
        gSch.toLp 2 volume := by
      apply Lp.ext
      filter_upwards [hbl.memLp_two.coeFn_toLp, gSch.coeFn_toLp 2 volume] with x hx1 hx2
      rw [hx1, hx2, hgSch_eq]
    rw [Lp.isLCTBandLimited_iff, hto, lct1DLIE_toLp] at hlp
    refine false_of_ae_abs_le Ω ?_
    filter_upwards [hlp, (lct1DSchwartz A gSch).coeFn_toLp 2 volume] with u hu1 hu2
    by_contra hnot
    have h0 : lct1DSchwartz A gSch u = 0 := hu2 ▸ hu1 (lt_of_not_ge hnot)
    rw [lct1DSchwartz_apply_of_eq_zero hb, hgSch_eq] at h0
    have hcpow : ((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (sl2_one_one_ne_zero hb)))
    exact absurd h0
      (mul_ne_zero (mul_ne_zero hcpow (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _))
  · rw [isLCTBandLimited_iff_isPaleyWiener_upChirp hb]
    let r : ℝ := A 0 0 / (2 * Real.pi * A 0 1); let c : ℂ := 1 - (r : ℂ) * Complex.I
    have hc_re_eq : c.re = 1 := by
      dsimp [c]; rw [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero]
    have hc_re : 0 < c.re := hc_re_eq ▸ zero_lt_one
    have hup_eq : upChirp A (fun x : ℝ ↦ Complex.exp (-(Real.pi * x ^ 2 : ℝ))) =
        fun x : ℝ ↦ Complex.exp (-Real.pi * c * (x : ℂ) ^ 2) := by
      ext x; rw [upChirp_apply, lctChirp_apply, ← Complex.exp_add]
      congr 1; dsimp [c, r]; push_cast; field_simp [Real.pi_ne_zero, hb]; ring
    rw [hup_eq]
    have hint : Integrable (fun x : ℝ ↦ Complex.exp (-Real.pi * c * (x : ℂ) ^ 2)) volume := by
      have hpc_re : 0 < (Real.pi * c).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hc_re_eq,
          mul_one]; exact Real.pi_pos
      refine (integrable_cexp_quadratic hpc_re 0 0).congr (.of_forall fun x ↦ ?_)
      simp [neg_mul]
    have hmem : MemLp (fun x : ℝ ↦ Complex.exp (-Real.pi * c * (x : ℂ) ^ 2)) 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
      refine (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * Real.pi)).congr
        (.of_forall fun x ↦ ?_)
      dsimp only; rw [Complex.norm_exp, ← Real.exp_nat_mul]; congr 1
      have hre : (-Real.pi * c * (x : ℂ) ^ 2).re = -(Real.pi * x ^ 2) := by
        rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul,
          Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, hc_re_eq, Complex.ofReal_re]; ring
      rw [hre]; ring
    intro hpw; have hvan := (isPaleyWiener_iff_fourier hint hmem).mp hpw
    rw [fourier_gaussian_pi hc_re] at hvan
    refine false_of_ae_abs_le (Ω / (2 * Real.pi * |A 0 1|)) ?_
    filter_upwards [hvan] with ξ hξ
    by_contra hnot; have h0 := hξ (lt_of_not_ge hnot)
    have hc0 : c ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hc_re; exact lt_irrefl 0 hc_re
    have hcpow : (1 : ℂ) / c ^ (1 / 2 : ℂ) ≠ 0 :=
      one_div_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hc0))
    exact absurd h0 (mul_ne_zero hcpow (Complex.exp_ne_zero _))

end Witnesses

end MeasureTheory

end
