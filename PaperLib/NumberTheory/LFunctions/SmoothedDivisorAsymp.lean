module

public import PaperLib.NumberTheory.LFunctions.SmoothedDivisorSum
public import Mathlib.Analysis.Fourier.FourierTransform

import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds

/-!
# Asymptotic Evaluation of Smoothed Divisor-Character Sums via Contour Shifting

Proves the unconditional uniform asymptotic evaluation
`DirichletCharacter.smoothedDivisorSum χ W N = χ.LFunction 1 * N * ∫ x, W x + O_W(√q)`
for primitive nonprincipal Dirichlet characters `χ` modulo `q > 1` and all `N ≥ q` under standard
Lean axioms, together with positive non-vacuity and level-one sharpness witnesses.

## Main declarations

* `DirichletCharacter.exists_norm_smoothedDivisorSum_sub_le`,
  `DirichletCharacter.exists_norm_smoothedDivisorSum_sub_fourier_zero_le`: uniform `O_W(√q)`
  asymptotic evaluation via Mellin inversion, rational pole subtraction, and vertical-strip contour
  shifting from `Re s = 2` to `Re s = -1 / 2`.
* `DirichletCharacter.exists_primitive_mod_three_smoothedDivisorSum_witness`,
  `DirichletCharacter.not_exists_norm_smoothedDivisorSum_sub_le_level_one`: positive non-vacuity
  witness for a primitive character modulo `3` (`q = 3, N = 3`) and sharpness witness at `q = 1`,
  `χ = 1` showing that `1 < q` (`χ ≠ 1`) cannot be omitted.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ContDiff FourierTransform LSeries.notation

namespace DirichletCharacter

/-! ### Section 1: Pole-subtraction kernel, contour shift to `Re s = -1 / 2`, and `L(1, χ)` bound -/

private lemma fourier_ofReal_zero (W : ℝ → ℝ) :
    𝓕 (fun x : ℝ ↦ (W x : ℂ)) 0 = ((∫ x : ℝ, W x : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul, integral_complex_ofReal]

private noncomputable def poleKernel (s : ℂ) : ℂ := 2 / ((s - 1) * (s + 1))

private noncomputable def poleKernelTime (x : ℝ) : ℂ :=
  if 0 < x ∧ x ≤ 1 then ((x⁻¹ - x : ℝ) : ℂ) else 0

private lemma poleKernelTime_integrand_eq {s : ℂ} {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (t : ℂ) ^ (s - 1) • poleKernelTime t = (t : ℂ) ^ (s - 2) - (t : ℂ) ^ s := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  simp only [poleKernelTime, ht.1, ht.2, and_self, ↓reduceIte, smul_eq_mul]
  have h1 : (t : ℂ) ^ (s - 2) = (t : ℂ) ^ (s - 1) * (t : ℂ)⁻¹ := by
    conv_lhs => rw [show s - 2 = (s - 1) + (-1 : ℂ) by ring, Complex.cpow_add _ _ ht_ne,
      Complex.cpow_neg_one]
  have h2 : (t : ℂ) ^ s = (t : ℂ) ^ (s - 1) * (t : ℂ) := by
    conv_lhs => rw [show s = (s - 1) + 1 by ring, Complex.cpow_add _ _ ht_ne, Complex.cpow_one]
  rw [h1, h2]; push_cast; ring

private lemma intervalIntegrable_cpow_zero_one {r : ℂ} (hr : -1 < r.re) :
    IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ r) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr).mono'
    (ContinuousOn.aestronglyMeasurable (fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const t r (Or.inr ht.1.ne')).continuousWithinAt)
      measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]

private lemma mellin_poleKernelTime_eq {s : ℂ} (hs : 1 < s.re) :
    mellin poleKernelTime s = poleKernel s := by
  rw [mellin]
  have hs2 : -1 < (s - 2).re := by simp; linarith
  have hs0 : -1 < s.re := by linarith
  have hi2 := intervalIntegrable_cpow_zero_one hs2
  have hi0 := intervalIntegrable_cpow_zero_one hs0
  have h_ioi :
      (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (s - 1) • poleKernelTime t) =
        ∫ t : ℝ in Set.Ioc 0 1, (t : ℂ) ^ (s - 1) • poleKernelTime t := by
    have hint_ioc : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • poleKernelTime t)
        (Set.Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hi2.sub hi0)).congr_fun
        (fun t ht ↦ (poleKernelTime_integrand_eq ht).symm) measurableSet_Ioc
    have hint_ioi : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • poleKernelTime t)
        (Set.Ioi 1) :=
      (integrableOn_zero (μ := volume) (s := Set.Ioi (1 : ℝ))).congr_fun (fun t ht ↦ by
        rw [Set.mem_Ioi] at ht; simp [poleKernelTime, not_le_of_gt ht]) measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_ioc hint_ioi]
    have hzero : (∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (s - 1) • poleKernelTime t) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        rw [Set.mem_Ioi] at ht; simp [poleKernelTime, not_le_of_gt ht]
    rw [hzero, add_zero]
  have hind :
      (∫ t : ℝ in Set.Ioc 0 1, (t : ℂ) ^ (s - 1) • poleKernelTime t) =
        ∫ t : ℝ in (0 : ℝ)..1, ((t : ℂ) ^ (s - 2) - (t : ℂ) ^ s) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ poleKernelTime_integrand_eq ht
  rw [h_ioi, hind, intervalIntegral.integral_sub hi2 hi0,
    integral_cpow (Or.inl hs2), integral_cpow (Or.inl hs0)]
  have hne1 : s - 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp only [sub_re, one_re, zero_re] at hre; linarith
  have hne_neg1 : s + 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp only [add_re, one_re, zero_re] at hre; linarith
  push_cast
  rw [show s - 2 + 1 = s - 1 by ring, Complex.zero_cpow hne1, Complex.zero_cpow hne_neg1,
    Complex.one_cpow, Complex.one_cpow]
  simp only [sub_zero, poleKernel]; field_simp [hne1, hne_neg1]; ring

private lemma norm_poleKernel_vertical_le {σ : ℝ} (h1 : σ ≠ 1) (hm1 : σ ≠ -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖poleKernel ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  have ha1 : 0 < |σ - 1| := abs_pos.mpr (sub_ne_zero.mpr h1)
  have ham1 : 0 < |σ + 1| := abs_pos.mpr (fun h ↦ hm1 (by linarith))
  refine ⟨2 / (|σ - 1| * |σ + 1|) + 2, by positivity, fun t ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have h_re1 : |σ - 1| ≤ ‖s - 1‖ := by
    have h : (s - 1).re = σ - 1 := by simp [s]
    simpa [h] using Complex.abs_re_le_norm (s - 1)
  have h_rem1 : |σ + 1| ≤ ‖s + 1‖ := by
    have h : (s + 1).re = σ + 1 := by simp [s]
    simpa [h] using Complex.abs_re_le_norm (s + 1)
  have h_im1 : |t| ≤ ‖s - 1‖ := by
    have h : (s - 1).im = t := by simp [s]
    simpa [h] using Complex.abs_im_le_norm (s - 1)
  have h_imm1 : |t| ≤ ‖s + 1‖ := by
    have h : (s + 1).im = t := by simp [s]
    simpa [h] using Complex.abs_im_le_norm (s + 1)
  have hnorm_s : ‖poleKernel s‖ = 2 / (‖s - 1‖ * ‖s + 1‖) := by
    simp only [poleKernel, norm_div, Complex.norm_ofNat, norm_mul]
  have h1_le : ‖poleKernel s‖ ≤ 2 / (|σ - 1| * |σ + 1|) := by
    rw [hnorm_s]
    exact div_le_div_of_nonneg_left zero_le_two (by positivity)
      (mul_le_mul h_re1 h_rem1 ham1.le (by positivity))
  have h2_le : t ^ 2 * ‖poleKernel s‖ ≤ 2 := by
    rw [hnorm_s]
    have htsq : t ^ 2 ≤ ‖s - 1‖ * ‖s + 1‖ := by
      rw [← sq_abs t, sq]; exact mul_le_mul h_im1 h_imm1 (abs_nonneg t) (norm_nonneg _)
    have hden_pos : 0 < ‖s - 1‖ * ‖s + 1‖ :=
      mul_pos (lt_of_lt_of_le ha1 h_re1) (lt_of_lt_of_le ham1 h_rem1)
    rw [mul_div_assoc', div_le_iff₀ hden_pos]; linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖poleKernel s‖ * (1 + t ^ 2) = ‖poleKernel s‖ + t ^ 2 * ‖poleKernel s‖ := by ring
    _ ≤ 2 / (|σ - 1| * |σ + 1|) + 2 := add_le_add h1_le h2_le

private lemma verticalIntegrable_poleKernel {σ : ℝ} (h1 : σ ≠ 1) (hm1 : σ ≠ -1) :
    Complex.VerticalIntegrable poleKernel σ := by
  obtain ⟨C, _, hbd⟩ := norm_poleKernel_vertical_le h1 hm1
  have hcont : Continuous (fun t : ℝ ↦ poleKernel ((σ : ℂ) + (t : ℂ) * I)) := by
    refine continuous_const.div ?_ fun t ↦ ?_
    · fun_prop
    · have hs1 : (σ : ℂ) + (t : ℂ) * I - 1 ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero, one_re, zero_re] at hre
        exact h1 (sub_eq_zero.mp hre)
      have hsm1 : (σ : ℂ) + (t : ℂ) * I + 1 ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero, one_re, zero_re] at hre
        exact hm1 (by linarith)
      exact mul_ne_zero hs1 hsm1
  exact (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hbd)

private lemma mellinInv_poleKernel_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    mellinInv 2 poleKernel x = ((x⁻¹ - x : ℝ) : ℂ) := by
  have heq : mellinInv 2 poleKernel x = mellinInv 2 (mellin poleKernelTime) x := by
    rw [mellinInv, mellinInv]; congr 1
    exact integral_congr_ae (.of_forall fun t ↦ by
      dsimp only; rw [mellin_poleKernelTime_eq (by simp)])
  rw [heq]
  have hconv : MellinConvergent poleKernelTime 2 := by
    rw [MellinConvergent]
    have hint_ioc : IntegrableOn
        (fun t : ℝ ↦ (t : ℂ) ^ ((2 : ℂ) - 1) • poleKernelTime t) (Set.Ioc 0 1) := by
      have hdom : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 1) :=
        integrableOn_const (by simp : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤)
      have hcont : ContinuousOn
          (fun t : ℝ ↦ (t : ℂ) ^ ((2 : ℂ) - 1) • ((t⁻¹ - t : ℝ) : ℂ)) (Set.Ioc 0 1) :=
        fun t ht ↦ ((Complex.continuousAt_ofReal_cpow_const t ((2 : ℂ) - 1)
          (Or.inr ht.1.ne')).smul
          (Complex.ofRealCLM.continuous.continuousAt.comp
            ((continuousAt_inv₀ ht.1.ne').sub continuousAt_id))).continuousWithinAt
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ ↦ (t : ℂ) ^ ((2 : ℂ) - 1) • poleKernelTime t)
          (volume.restrict (Set.Ioc 0 1)) :=
        (hcont.aestronglyMeasurable measurableSet_Ioc).congr
          (Filter.Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun t ht ↦ by
            simp [poleKernelTime, ht.1, ht.2])
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [poleKernelTime, ht.1, ht.2, and_self, ↓reduceIte, norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1, sub_re, re_ofNat, one_re,
        Complex.norm_real, Real.norm_eq_abs]
      have h1inv : 1 ≤ t⁻¹ := (one_le_inv₀ ht.1).mpr ht.2
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        abs_of_nonneg (sub_nonneg.mpr (by linarith [ht.2]))]
      nlinarith [ht.1, ht.2, mul_inv_cancel₀ ht.1.ne']
    have hint_ioi : IntegrableOn
        (fun t : ℝ ↦ (t : ℂ) ^ ((2 : ℂ) - 1) • poleKernelTime t) (Set.Ioi 1) :=
      (integrableOn_zero (μ := volume) (s := Set.Ioi (1 : ℝ))).congr_fun (fun t ht ↦ by
        rw [Set.mem_Ioi] at ht; simp [poleKernelTime, not_le_of_gt ht]) measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hint_ioc.union hint_ioi
  have hvint : Complex.VerticalIntegrable (mellin poleKernelTime) 2 :=
    (verticalIntegrable_poleKernel (σ := 2) (by norm_num) (by norm_num)).congr
      (.of_forall fun t ↦ (mellin_poleKernelTime_eq (by simp)).symm)
  have hcont : ContinuousAt poleKernelTime x :=
    (Complex.ofRealCLM.continuous.continuousAt.comp
      ((continuousAt_inv₀ hx0.ne').sub continuousAt_id)).congr
      (Filter.Eventually.mono (Ioo_mem_nhds hx0 hx1) fun y hy ↦ by
        simp [poleKernelTime, hy.1, hy.2.le])
  rw [mellinInv_mellin_eq 2 poleKernelTime hx0 hconv hvint hcont]
  simp [poleKernelTime, hx0, hx1.le]

private lemma norm_mellinInv_poleKernel_neg_half_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖mellinInv (-1 / 2) poleKernel x‖ ≤ 3 := by
  have hbd := norm_mellinInv_le (-1 / 2) poleKernel hx0
  have hx_rpow : x ^ (-(-1 / 2 : ℝ)) ≤ 1 := by
    rw [show (-(-1 / 2 : ℝ) : ℝ) = 1 / 2 by norm_num]
    exact Real.rpow_le_one hx0.le hx1 (by norm_num)
  have hint_le : (∫ t : ℝ, ‖poleKernel (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖) ≤ 6 * Real.pi := by
    have hpt : ∀ t : ℝ,
        ‖poleKernel (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 6 * (1 + t ^ 2)⁻¹ := by
      intro t
      set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
      have h_re1 : (3 / 2 : ℝ) ≤ ‖s - 1‖ := by
        have h : |(s - 1).re| = 3 / 2 := by
          simp only [s, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero, one_re]; norm_num
        linarith [Complex.abs_re_le_norm (s - 1)]
      have h_rem1 : (1 / 2 : ℝ) ≤ ‖s + 1‖ := by
        have h : |(s + 1).re| = 1 / 2 := by
          simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero, one_re]; norm_num
        linarith [Complex.abs_re_le_norm (s + 1)]
      have h_im1 : |t| ≤ ‖s - 1‖ := by
        have h : (s - 1).im = t := by simp [s]
        simpa [h] using Complex.abs_im_le_norm (s - 1)
      have h_imm1 : |t| ≤ ‖s + 1‖ := by
        have h : (s + 1).im = t := by simp [s]
        simpa [h] using Complex.abs_im_le_norm (s + 1)
      have hden_pos : 0 < ‖s - 1‖ * ‖s + 1‖ := by nlinarith
      rw [poleKernel, norm_div, Complex.norm_ofNat, norm_mul, ← div_eq_mul_inv,
        div_le_div_iff₀ hden_pos (by positivity)]
      have h1 : (3 / 4 : ℝ) ≤ ‖s - 1‖ * ‖s + 1‖ := by nlinarith
      have h2 : t ^ 2 ≤ ‖s - 1‖ * ‖s + 1‖ := by
        rw [← sq_abs t, sq]; exact mul_le_mul h_im1 h_imm1 (abs_nonneg t) (norm_nonneg _)
      nlinarith
    have hv := verticalIntegrable_poleKernel (σ := -1 / 2) (by norm_num) (by norm_num)
    refine (integral_mono hv.norm (integrable_inv_one_add_sq.const_mul 6) hpt).trans_eq ?_
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  calc ‖mellinInv (-1 / 2) poleKernel x‖
      ≤ (2 * Real.pi)⁻¹ * x ^ (-(-1 / 2 : ℝ)) *
          ∫ t : ℝ, ‖poleKernel (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ := hbd
    _ ≤ (2 * Real.pi)⁻¹ * 1 * (6 * Real.pi) := by gcongr
    _ = 3 := by field_simp [hpi.ne']; norm_num

private lemma norm_riemannZeta_neg_half_add_mul_I_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) := by
  obtain ⟨Cχ, _, hχ⟩ := RiemannZeta.exists_norm_chi_factor_le (B := 3 / 2) (by norm_num)
  refine ⟨3 * Cχ, by positivity, fun t ↦ ?_⟩
  set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  set w : ℂ := 1 - s
  have hw_re : w.re = 3 / 2 := by simp [w, s]; norm_num
  have hw_im : |w.im| = |t| := by simp [w, s]
  have hw_not_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h ↦ by
    have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_ne_one : w ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp only [one_re] at this; linarith
  have hfe := riemannZeta_one_sub hw_not_neg hw_ne_one
  rw [show 1 - w = s by simp [w]] at hfe
  have hχ_bd := hχ w (by linarith) (by linarith)
  rw [hw_re, hw_im, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_one] at hχ_bd
  have hζ_bd := RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith : 1 < w.re)
  rw [hw_re, show 1 + 1 / ((3 / 2 : ℝ) - 1) = 3 by norm_num] at hζ_bd
  rw [hfe, norm_mul]
  exact (mul_le_mul hχ_bd hζ_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma norm_sin_pi_mul_div_two_le_aux (s : ℂ) :
    ‖Complex.sin (π * s / 2)‖ ≤ Real.exp (π * |s.im| / 2) := by
  rw [Complex.sin]
  have him1 : (-(π * s / 2) * I).re = π * s.im / 2 := by
    simp [Complex.mul_re, Complex.div_ofNat_re]
  have him2 : (π * s / 2 * I).re = -(π * s.im / 2) := by
    simp [Complex.mul_re, Complex.div_ofNat_re]
  calc ‖((Complex.exp (-(π * s / 2) * I) - Complex.exp (π * s / 2 * I)) * I) / 2‖
      = ‖Complex.exp (-(π * s / 2) * I) - Complex.exp (π * s / 2 * I)‖ / 2 := by
          rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-(π * s / 2) * I)‖ + ‖Complex.exp (π * s / 2 * I)‖) / 2 := by
          gcongr; exact norm_sub_le _ _
    _ = (Real.exp (π * s.im / 2) + Real.exp (-(π * s.im / 2))) / 2 := by
          rw [Complex.norm_exp, Complex.norm_exp, him1, him2]
    _ ≤ (Real.exp (π * |s.im| / 2) + Real.exp (π * |s.im| / 2)) / 2 := by
          gcongr
          · have : s.im ≤ |s.im| := le_abs_self s.im; nlinarith [Real.pi_pos]
          · have : -s.im ≤ |s.im| := neg_le_abs s.im; nlinarith [Real.pi_pos]
    _ = Real.exp (π * |s.im| / 2) := by ring

private lemma exists_norm_odd_chi_factor_le_aux {B : ℝ} (hB : (1 / 2 : ℝ) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ B →
      ‖Complex.Gammaℂ s * Complex.sin (π * s / 2)‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) := by
  obtain ⟨_, c₂, _, _, hst⟩ := RiemannZeta.exists_stirling_bounds_on_strip (B := B) (by linarith)
  refine ⟨2 * c₂, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hGamma := (hst s (by linarith) hs_hi).2
  have h2pi : ‖(2 * (π : ℂ)) ^ (-s)‖ ≤ 1 := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  rw [Complex.Gammaℂ_def, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (π : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ * ‖Complex.sin (π * s / 2)‖
      ≤ 2 * 1 * (c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2)) *
          Real.exp (π * |s.im| / 2) := by gcongr; exact norm_sin_pi_mul_div_two_le_aux s
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) *
          (Real.exp (-π * |s.im| / 2) * Real.exp (π * |s.im| / 2)) := by ring
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) := by
          rw [← Real.exp_add, show -π * |s.im| / 2 + π * |s.im| / 2 = 0 by ring, Real.exp_zero,
            mul_one]

private lemma norm_LFunction_three_halves_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {w : ℂ} (hw : w.re = 3 / 2) :
    ‖χ.LFunction w‖ ≤ ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hw1 : 1 < w.re := by linarith
  have hLsum := χ.LSeriesSummable_of_one_lt_re hw1
  have hzeta : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  rw [χ.LFunction_eq_LSeries hw1, LSeries]
  refine (norm_tsum_le_tsum_norm hLsum.norm).trans (hLsum.norm.tsum_le_tsum (fun n ↦ ?_) hzeta)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [LSeries.term_of_ne_zero hn0, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), hw, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (by positivity)) (χ.norm_le_one _)

private lemma norm_LFunction_neg_half_add_mul_I_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ t : ℝ,
        ‖χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ C * (q : ℝ) * (1 + |t|) := by
  obtain ⟨C_even, _, hfe_even⟩ :=
    RiemannZeta.exists_norm_chi_factor_le (B := 3 / 2) (by norm_num)
  obtain ⟨C_odd, _, hfe_odd⟩ :=
    exists_norm_odd_chi_factor_le_aux (B := 3 / 2) (by norm_num)
  set C_inv : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hC_inv_nn : 0 ≤ C_inv := tsum_nonneg fun n ↦ by positivity
  set C_tot : ℝ := max C_even C_odd * C_inv + 1
  refine ⟨C_tot, by positivity, fun {q} _ χ hprim hne t ↦ ?_⟩
  set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  set w : ℂ := 1 - s
  have hw_re : w.re = 3 / 2 := by simp [w, s]; norm_num
  have hw_im : |w.im| = |t| := by simp [w, s]
  have hroot : ‖χ.rootNumber‖ = 1 := norm_rootNumber_of_isPrimitive hprim
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hqpow : ‖(q : ℂ) ^ (w - 1 / 2)‖ = (q : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
    have hre : (w - 1 / 2).re = 1 := by rw [sub_re, hw_re]; norm_num
    rw [hre, Real.rpow_one]
  have hLinv : ‖χ⁻¹.LFunction w‖ ≤ C_inv := norm_LFunction_three_halves_le χ⁻¹ hw_re
  have h_prod : ∀ F : ℂ, ‖F‖ ≤ max C_even C_odd * (1 + |t|) →
      ‖χ.rootNumber * (q : ℂ) ^ (w - 1 / 2) * F * χ⁻¹.LFunction w‖ ≤
        C_tot * (q : ℝ) * (1 + |t|) := by
    intro F hF
    rw [norm_mul, norm_mul, norm_mul, hroot, one_mul, hqpow]
    calc (q : ℝ) * ‖F‖ * ‖χ⁻¹.LFunction w‖
        ≤ (q : ℝ) * (max C_even C_odd * (1 + |t|)) * C_inv := by gcongr
      _ = (max C_even C_odd * C_inv) * (q : ℝ) * (1 + |t|) := by ring
      _ ≤ C_tot * (q : ℝ) * (1 + |t|) := by gcongr; linarith
  rcases χ.even_or_odd with he | ho
  · have hfe := LFunction_one_sub_eq_of_even hprim hne he (s := w) (by linarith)
    rw [show 1 - w = s by simp [w]] at hfe
    rw [hfe, show χ.rootNumber * (q : ℂ) ^ (w - 1 / 2) * Complex.Gammaℂ w *
        Complex.cos (π * w / 2) * χ⁻¹.LFunction w =
        χ.rootNumber * (q : ℂ) ^ (w - 1 / 2) * (Complex.Gammaℂ w * Complex.cos (π * w / 2)) *
        χ⁻¹.LFunction w by ring]
    refine h_prod _ ?_
    have h := hfe_even w (by linarith) (by linarith)
    rw [show (2 : ℂ) * (2 * (π : ℂ)) ^ (-w) * Complex.Gamma w * Complex.cos (π * w / 2) =
        Complex.Gammaℂ w * Complex.cos (π * w / 2) by rw [Complex.Gammaℂ_def],
      hw_re, hw_im, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hfe := LFunction_one_sub_eq_of_odd hprim hne ho (s := w) (by linarith)
    rw [show 1 - w = s by simp [w]] at hfe
    rw [hfe, show χ.rootNumber * (q : ℂ) ^ (w - 1 / 2) * Complex.Gammaℂ w *
        Complex.sin (π * w / 2) * χ⁻¹.LFunction w =
        χ.rootNumber * (q : ℂ) ^ (w - 1 / 2) * (Complex.Gammaℂ w * Complex.sin (π * w / 2)) *
        χ⁻¹.LFunction w by ring]
    refine h_prod _ ?_
    have h := hfe_odd w (by linarith) (by linarith)
    rw [hw_re, hw_im, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma integrable_cpow_smul_of_verticalIntegrable (f : ℂ → ℂ) {σ x : ℝ}
    (hv : Complex.VerticalIntegrable f σ) (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) • f ((σ : ℂ) + (t : ℂ) * I)) := by
  have hcont : Continuous (fun t : ℝ ↦ (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) :=
    (by fun_prop : Continuous fun t : ℝ ↦ -((σ : ℂ) + (t : ℂ) * I)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  refine (hv.norm.const_mul (x ^ (-σ))).mono'
    (hcont.aestronglyMeasurable.smul hv.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp

private lemma smoothedDivisorSum_sub_main_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hprim : χ.IsPrimitive)
    {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (hsupp : Function.support W ⊆ Set.Icc (1 / 2) 1)
    {N : ℝ} (hN : (q : ℝ) ≤ N) :
    let Φ : ℂ → ℂ := fun s ↦ mellin (fun x : ℝ ↦ (W x : ℂ)) s
    let c₀ : ℂ := χ.LFunction 1 * Φ 1
    let F : ℂ → ℂ := fun s ↦ riemannZeta s * χ.LFunction s * Φ s
    smoothedDivisorSum χ W N - c₀ * (N : ℂ) =
      mellinInv (-1 / 2) F (1 / N) - c₀ * mellinInv (-1 / 2) poleKernel (1 / N) -
        c₀ * ((1 / N : ℝ) : ℂ) := by
  intro Φ c₀ F
  have hne : χ ≠ 1 := fun h ↦ by
    have hcond : χ.conductor = q := (isPrimitive_def χ).mp hprim
    rw [h, conductor_one] at hcond; omega
  have hN_gt1 : 1 < N := lt_of_lt_of_le (by exact_mod_cast hq) hN
  have hN_pos : 0 < N := by linarith
  have h1N_pos : 0 < 1 / N := by positivity
  have h1N_lt1 : 1 / N < 1 := (div_lt_one hN_pos).mpr hN_gt1
  set U : Set ℂ := {s : ℂ | -1 < s.re ∧ s.re < 3}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hΦ_diff : Differentiable ℂ Φ := differentiable_mellin_ofReal hW hsupp
  have hL_diff : Differentiable ℂ χ.LFunction := differentiable_LFunction hne
  set H : ℂ → ℂ := fun s ↦ χ.LFunction s * Φ s - c₀ * (2 / (s + 1))
  have hH_diff : DifferentiableOn ℂ H U := fun s hs ↦ by
    dsimp only [U] at hs; rw [Set.mem_ofPred_eq] at hs
    have hs1 : s + 1 ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp only [add_re, one_re, zero_re] at hre; linarith [hs.1]
    exact ((hL_diff s).mul (hΦ_diff s)).sub (((differentiableAt_const (2 : ℂ)).div
      (differentiableAt_id.add (differentiableAt_const (1 : ℂ))) hs1).const_mul
      c₀) |>.differentiableWithinAt
  have hH_one : H 1 = 0 := by simp only [H, c₀]; norm_num
  set G : ℂ → ℂ := fun s ↦ riemannZeta₀ s * χ.LFunction s * Φ s + dslope H 1 s
  have hG_diff : DifferentiableOn ℂ G U := by
    have hH_an : AnalyticAt ℂ H 1 := (hH_diff.analyticOnNhd hU) 1 (by simp [U])
    have hdsl_diff : DifferentiableOn ℂ (dslope H 1) U := fun s hs ↦ by
      rcases eq_or_ne s 1 with rfl | hs1
      · exact (hH_an.dslope 1).differentiableAt.differentiableWithinAt
      · exact (differentiableWithinAt_dslope_of_ne hs1).mpr (hH_diff s hs)
    exact (((differentiable_riemannZeta₀.mul hL_diff).mul hΦ_diff).differentiableOn).add hdsl_diff
  have hG_eq : ∀ s : ℂ, s ≠ 1 → s + 1 ≠ 0 → G s = F s - c₀ * poleKernel s := by
    intro s hs1 hsp1
    simp only [G, F, poleKernel, dslope_of_ne H hs1, slope, vsub_eq_sub, hH_one, sub_zero,
      smul_eq_mul, H, riemannZeta_eq_inv_sub_add hs1]
    field_simp [sub_ne_zero.mpr hs1, hsp1]; ring
  obtain ⟨Cζ, Aζ, hCζ, hAζ, hζ_strip⟩ :=
    RiemannZeta.exists_norm_riemannZeta_le_on_strip (-1 / 2) 2
  obtain ⟨CL, AL, BL, hCL, hAL, hBL, hL_strip⟩ :=
    DirichletCharacter.exists_norm_LFunction_le_on_strip (-1 / 2) 2
  set k : ℕ := ⌈Aζ + BL⌉₊ + 2
  obtain ⟨CW, hCW, hW_strip⟩ := exists_norm_mellin_vertical_le hW hsupp (-1 / 2) k
  have hk_ge : Aζ + BL + 2 ≤ (k : ℝ) := by
    have hceil : Aζ + BL ≤ (⌈Aζ + BL⌉₊ : ℝ) := Nat.le_ceil _
    have hk_eq : (k : ℝ) = (⌈Aζ + BL⌉₊ : ℝ) + 2 := by simp [k]
    linarith
  have hF_bd : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ t : ℝ, 1 ≤ |t| →
      ‖F ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        Cζ * (CL * (q : ℝ) ^ AL * 4 ^ BL) * CW * (1 + |t|) ^ (-2 : ℝ) := by
    intro σ hσ t ht
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have h1 : ‖riemannZeta s‖ ≤ Cζ * (1 + |t|) ^ Aζ := by
      rw [← hs_im]; exact hζ_strip s (hs_re ▸ hσ.1) (hs_re ▸ hσ.2) (hs_im ▸ ht)
    have h2 : ‖χ.LFunction s‖ ≤ CL * (q : ℝ) ^ AL * 4 ^ BL * (1 + |t|) ^ BL := by
      have hL := hL_strip χ hprim hne s (hs_re ▸ hσ.1) (hs_re ▸ hσ.2)
      rw [hs_im] at hL
      have hpow4 : (|t| + 4) ^ BL ≤ 4 ^ BL * (1 + |t|) ^ BL := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) (by positivity)
      exact (hL.trans (mul_le_mul_of_nonneg_left hpow4 (by positivity))).trans_eq (by ring)
    have h3 : ‖Φ s‖ ≤ CW * (1 + |t|) ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity), mul_comm]
      exact hW_strip σ hσ.1 t
    have hpow_comb : (1 + |t|) ^ Aζ * (1 + |t|) ^ BL * (1 + |t|) ^ (-(k : ℝ)) ≤
        (1 + |t|) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)
    dsimp only [F]; rw [norm_mul, norm_mul]
    calc ‖riemannZeta s‖ * ‖χ.LFunction s‖ * ‖Φ s‖
        ≤ (Cζ * (1 + |t|) ^ Aζ) * (CL * (q : ℝ) ^ AL * 4 ^ BL * (1 + |t|) ^ BL) *
            (CW * (1 + |t|) ^ (-(k : ℝ))) := by gcongr
      _ = Cζ * (CL * (q : ℝ) ^ AL * 4 ^ BL) * CW *
            ((1 + |t|) ^ Aζ * (1 + |t|) ^ BL * (1 + |t|) ^ (-(k : ℝ))) := by ring
      _ ≤ Cζ * (CL * (q : ℝ) ^ AL * 4 ^ BL) * CW * (1 + |t|) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow_comb (by positivity)
  set MF : ℝ := Cζ * (CL * (q : ℝ) ^ AL * 4 ^ BL) * CW
  have hMF_nn : 0 ≤ MF := by positivity
  have hG_bd : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ t : ℝ, 1 ≤ |t| →
      ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ (MF + 4 * ‖c₀‖) * (1 + |t|)⁻¹ := by
    intro σ hσ t ht
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have him_ne : s.im ≠ 0 := by
      have h_im : s.im = t := by simp [s]
      rw [h_im]; intro h0; rw [h0, abs_zero] at ht; linarith
    have hs1 : s ≠ 1 := fun h ↦ him_ne (by rw [h, one_im])
    have hsp1 : s + 1 ≠ 0 := fun h ↦ him_ne (by
      have := congrArg Complex.im h
      simp only [add_im, one_im, add_zero, zero_im] at this
      exact this)
    rw [hG_eq s hs1 hsp1]
    have hF1 : ‖F s‖ ≤ MF * (1 + |t|)⁻¹ := by
      refine (hF_bd σ hσ t ht).trans (mul_le_mul_of_nonneg_left ?_ hMF_nn)
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg t])
    have hM1 : ‖c₀ * poleKernel s‖ ≤ 4 * ‖c₀‖ * (1 + |t|)⁻¹ := by
      have hs_im1 : |t| ≤ ‖s - 1‖ := by
        have h : (s - 1).im = t := by simp [s]
        simpa [h] using Complex.abs_im_le_norm (s - 1)
      have hs_imm1 : |t| ≤ ‖s + 1‖ := by
        have h : (s + 1).im = t := by simp [s]
        simpa [h] using Complex.abs_im_le_norm (s + 1)
      have hden_pos : 0 < ‖s - 1‖ * ‖s + 1‖ :=
        mul_pos (lt_of_lt_of_le (by linarith) hs_im1) (lt_of_lt_of_le (by linarith) hs_imm1)
      have hpole : ‖poleKernel s‖ ≤ 4 * (1 + |t|)⁻¹ := by
        rw [poleKernel, norm_div, Complex.norm_ofNat, norm_mul, ← div_eq_mul_inv,
          div_le_div_iff₀ hden_pos (by positivity)]
        have hsq : |t| * |t| ≤ ‖s - 1‖ * ‖s + 1‖ :=
          mul_le_mul hs_im1 hs_imm1 (abs_nonneg t) (norm_nonneg _)
        nlinarith
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hpole (norm_nonneg c₀)).trans_eq (by ring)
    exact (norm_sub_le _ _).trans ((add_le_add hF1 hM1).trans_eq (by ring))
  have hF_vint : ∀ σ : ℝ, σ ∈ Set.Icc (-1 / 2 : ℝ) 2 → σ ≠ 1 →
      Complex.VerticalIntegrable F σ := by
    intro σ hσ hσ1
    have hcont : Continuous (fun t : ℝ ↦ F ((σ : ℂ) + (t : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hs1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
          have hre := congrArg Complex.re h
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero, one_re] at hre
          exact hσ1 hre
        exact (((differentiableAt_riemannZeta hs1).continuousAt.mul
          (hL_diff.continuous.continuousAt)).mul
          (hΦ_diff.continuous.continuousAt)).comp
          (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I) (by fun_prop)
    obtain ⟨M_c, hM_c⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine (integrable_inv_one_add_sq.const_mul (2 * (max M_c 0 + MF))).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    have hM_nn : 0 ≤ max M_c 0 := le_max_right _ _
    by_cases ht : |t| ≤ 1
    · have h1 : ‖F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ max M_c 0 :=
        (hM_c t (abs_le.mp ht)).trans (le_max_left _ _)
      have h2 : (1 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]; nlinarith [sq_abs t, abs_le.mp ht]
      calc ‖F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ max M_c 0 + MF := by linarith
        _ ≤ (max M_c 0 + MF) * (2 * (1 + t ^ 2)⁻¹) := le_mul_of_one_le_right (by positivity) h2
        _ = (2 * (max M_c 0 + MF)) * (1 + t ^ 2)⁻¹ := by ring
    · have ht1 : 1 ≤ |t| := le_of_not_ge ht
      have h1 : (1 + |t|) ^ (-2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg t, sq_abs t])
      calc ‖F ((σ : ℂ) + (t : ℂ) * I)‖
          ≤ MF * (1 + |t|) ^ (-2 : ℝ) := hF_bd σ hσ t ht1
        _ ≤ MF * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h1 hMF_nn
        _ ≤ (2 * (max M_c 0 + MF)) * (1 + t ^ 2)⁻¹ := by gcongr; linarith
  have hline_ne : ∀ (σ t : ℝ), σ ≠ 1 → σ ≠ -1 →
      ((σ : ℂ) + (t : ℂ) * I ≠ 1) ∧ ((σ : ℂ) + (t : ℂ) * I + 1 ≠ 0) := fun σ t h1 hm1 ↦ by
    have hre : ∀ z : ℂ, ((σ : ℂ) + (t : ℂ) * I) = z → σ = z.re := fun z hz ↦ by
      have := congrArg Complex.re hz
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero] at this
      exact this
    exact ⟨fun h ↦ h1 (by simpa using hre 1 h),
      fun h ↦ hm1 (by simpa using hre (-1) (by linear_combination h))⟩
  have hG_vint : ∀ σ : ℝ, σ ∈ Set.Icc (-1 / 2 : ℝ) 2 → σ ≠ 1 → σ ≠ -1 →
      Complex.VerticalIntegrable G σ := fun σ hσ h1 hm1 ↦
    ((hF_vint σ hσ h1).sub ((verticalIntegrable_poleKernel h1 hm1).const_mul c₀)).congr
      (.of_forall fun t ↦ (hG_eq _ (hline_ne σ t h1 hm1).1 (hline_ne σ t h1 hm1).2).symm)
  have hshift := mellinInv_eq_of_differentiableOn_strip (a := -1) (b := 3)
    (c₁ := 2) (c₂ := -1 / 2) (x := 1 / N) (by norm_num) (by norm_num) h1N_pos hG_diff
    (hG_vint 2 (by norm_num) (by norm_num) (by norm_num))
    (hG_vint (-1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (fun ε hε ↦ by
      refine ⟨max 1 ((MF + 4 * ‖c₀‖) / ε), fun t ht σ hσ ↦ ?_⟩
      have hmin : min (2 : ℝ) (-1 / 2) = -1 / 2 := by norm_num
      have hmax : max (2 : ℝ) (-1 / 2) = 2 := by norm_num
      rw [hmin, hmax] at hσ
      have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
      have hteps : (MF + 4 * ‖c₀‖) / ε ≤ |t| := (le_max_right _ _).trans ht
      have hbd := hG_bd σ hσ t ht1
      rcases eq_or_ne (MF + 4 * ‖c₀‖) 0 with h0 | hpos
      · rw [h0, zero_mul] at hbd; exact hbd.trans hε.le
      · have hMpos : 0 < MF + 4 * ‖c₀‖ := lt_of_le_of_ne (by positivity) (Ne.symm hpos)
        have hinv : (1 + |t|)⁻¹ ≤ ε / (MF + 4 * ‖c₀‖) := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hMpos, one_mul,
            mul_comm ε, ← div_le_iff₀ hε]
          linarith
        exact (hbd.trans (mul_le_mul_of_nonneg_left hinv hMpos.le)).trans_eq
          (mul_div_cancel₀ ε hMpos.ne'))
  have h_unfold : ∀ σ : ℝ, σ ∈ Set.Icc (-1 / 2 : ℝ) 2 → σ ≠ 1 → σ ≠ -1 →
      mellinInv σ G (1 / N) = mellinInv σ F (1 / N) - c₀ * mellinInv σ poleKernel (1 / N) := by
    intro σ hσ h1 hm1
    have hF_int := integrable_cpow_smul_of_verticalIntegrable F (hF_vint σ hσ h1) h1N_pos
    have hM_int := integrable_cpow_smul_of_verticalIntegrable (fun s ↦ c₀ * poleKernel s)
      ((verticalIntegrable_poleKernel h1 hm1).const_mul c₀) h1N_pos
    rw [mellinInv, mellinInv, mellinInv]
    have hcongr : (∫ t : ℝ, ((1 / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) •
        G ((σ : ℂ) + (t : ℂ) * I)) =
        ∫ t : ℝ, (((1 / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) •
          F ((σ : ℂ) + (t : ℂ) * I) -
          ((1 / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) •
            (c₀ * poleKernel ((σ : ℂ) + (t : ℂ) * I))) :=
      integral_congr_ae (.of_forall fun t ↦ by
        dsimp only; rw [hG_eq _ (hline_ne σ t h1 hm1).1 (hline_ne σ t h1 hm1).2, smul_sub])
    rw [hcongr, integral_sub hF_int hM_int]
    have hcmul : (∫ t : ℝ, ((1 / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) •
        (c₀ * poleKernel ((σ : ℂ) + (t : ℂ) * I))) =
        c₀ * ∫ t : ℝ, ((1 / N : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) •
          poleKernel ((σ : ℂ) + (t : ℂ) * I) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun t ↦ by simp only [smul_eq_mul]; ring)
    rw [hcmul, Complex.real_smul, Complex.real_smul, Complex.real_smul]; ring
  rw [h_unfold 2 (by norm_num) (by norm_num) (by norm_num),
    h_unfold (-1 / 2) (by norm_num) (by norm_num) (by norm_num),
    ← smoothedDivisorSum_eq_mellinInv_two χ hW hsupp hN_pos,
    mellinInv_poleKernel_eq h1N_pos h1N_lt1] at hshift
  have hpoly : ((((1 / N : ℝ)⁻¹ - (1 / N : ℝ) : ℝ) : ℂ)) =
      (N : ℂ) - ((1 / N : ℝ) : ℂ) := by push_cast; rw [one_div, inv_inv]
  rw [hpoly] at hshift
  linear_combination hshift

private lemma norm_LFunction_one_le_three_add_log {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hne : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ 3 + Real.log q := by
  have hrep := χ.LFunction_eq_mul_integral hne (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  rw [one_mul] at hrep
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, χ k) =O[atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) :=
    Asymptotics.isBigO_iff.mpr ⟨q, Filter.Eventually.of_forall fun n ↦ by
      simpa using χ.norm_sum_Icc_le_level hne n⟩
  have hint : IntegrableOn
      (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((1 : ℂ) + 1)))
      (Set.Ioi 1) :=
    TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO (χ ·) hO (s := 1) (by norm_num)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hsplit :
      (∫ t : ℝ in Set.Ioi 1, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((1 : ℂ) + 1))) =
        (∫ t : ℝ in Set.Ioc 1 (q : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((1 : ℂ) + 1))) +
        (∫ t : ℝ in Set.Ioi (q : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((1 : ℂ) + 1))) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hq1,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hq1))]
  have h_ioc :
      ‖∫ t : ℝ in Set.Ioc 1 (q : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((1 : ℂ) + 1))‖ ≤ Real.log q := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc 1 (q : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hq1).mp
        (intervalIntegral.intervalIntegrable_inv (f := id)
          (fun t ht ↦ by rw [Set.uIcc_of_le hq1, Set.mem_Icc] at ht; change t ≠ 0; linarith [ht.1])
          continuousOn_id)
    have hle :
        ‖∫ t : ℝ in Set.Ioc 1 (q : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((1 : ℂ) + 1))‖ ≤
          ∫ t : ℝ in Set.Ioc 1 (q : ℝ), t⁻¹ := by
      refine (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (hint.mono_set Set.Ioc_subset_Ioi_self).norm hdom
          measurableSet_Ioc fun t ht ↦ ?_)
      have ht_pos : 0 < t := by linarith [ht.1]
      have hsum_le : ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k‖ ≤ t := by
        calc ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k‖
            ≤ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ‖χ k‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ χ.norm_le_one k
          _ = (⌊t⌋₊ : ℝ) := by simp
          _ ≤ t := Nat.floor_le ht_pos.le
      have hcp : ‖(t : ℂ) ^ (-((1 : ℂ) + 1))‖ = t ^ (-2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp only [neg_re, add_re, one_re]; norm_num
      rw [norm_mul, hcp]
      calc ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k‖ * t ^ (-2 : ℝ)
          ≤ t * t ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hsum_le (by positivity)
        _ = t⁻¹ := by
            rw [show t * t ^ (-2 : ℝ) = t ^ (1 : ℝ) * t ^ (-2 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add ht_pos]
            norm_num [Real.rpow_neg_one]
    refine hle.trans_eq ?_
    rw [← intervalIntegral.integral_of_le hq1, integral_inv_of_pos zero_lt_one hq_pos, div_one]
  have h_ioi :
      ‖∫ t : ℝ in Set.Ioi (q : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((1 : ℂ) + 1))‖ ≤ 1 := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (q : ℝ) * t ^ (-2 : ℝ)) (Set.Ioi (q : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hq_pos).const_mul _
    have hle :
        ‖∫ t : ℝ in Set.Ioi (q : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((1 : ℂ) + 1))‖ ≤
          ∫ t : ℝ in Set.Ioi (q : ℝ), (q : ℝ) * t ^ (-2 : ℝ) := by
      refine (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (hint.mono_set (Set.Ioi_subset_Ioi hq1)).norm hdom
          measurableSet_Ioi fun t ht ↦ ?_)
      have ht_pos : 0 < t := hq_pos.trans ht
      have hcp : ‖(t : ℂ) ^ (-((1 : ℂ) + 1))‖ = t ^ (-2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp only [neg_re, add_re, one_re]; norm_num
      rw [norm_mul, hcp]
      exact mul_le_mul_of_nonneg_right (χ.norm_sum_Icc_le_level hne ⌊t⌋₊) (by positivity)
    refine hle.trans_eq ?_
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hq_pos]
    norm_num [Real.rpow_neg_one]
  rw [hrep, hsplit]
  exact (norm_add_le _ _).trans (by linarith [add_le_add h_ioc h_ioi])

private lemma three_add_log_le_five_mul_sqrt {q : ℕ} (hq : 1 ≤ q) :
    3 + Real.log q ≤ 5 * Real.sqrt q := by
  set x : ℝ := Real.sqrt q
  have hx1 : 1 ≤ x := Real.one_le_sqrt.mpr (by exact_mod_cast hq)
  have hx_pos : 0 < x := by linarith
  have hlog_eq : Real.log q = 2 * Real.log x := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg q), Real.log_pow]; ring
  linarith [Real.log_le_sub_one_of_pos hx_pos]

/-! ### Section 2: Main asymptotic evaluation theorems -/

/-- **Unconditional asymptotic evaluation of smoothed divisor-character sums**:
for any smooth weight `W : ℝ → ℝ` supported in `[1 / 2, 1]`, there exists `C > 0`
(depending only on `W`) such that for every primitive Dirichlet character `χ` modulo `q > 1`
and every real `N ≥ q`,
`‖smoothedDivisorSum χ W N - χ.LFunction 1 * N * ∫ x, W x‖ ≤ C * √q`. -/
theorem exists_norm_smoothedDivisorSum_sub_le
    {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (hsupp : Function.support W ⊆ Set.Icc (1 / 2) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      1 < q → χ.IsPrimitive → ∀ {N : ℝ}, (q : ℝ) ≤ N →
        ‖smoothedDivisorSum χ W N - χ.LFunction 1 * (N : ℂ) * ((∫ x : ℝ, W x : ℝ) : ℂ)‖ ≤
          C * Real.sqrt q := by
  obtain ⟨Cζ, _, hζ⟩ := norm_riemannZeta_neg_half_add_mul_I_le
  obtain ⟨CL, _, hL⟩ := norm_LFunction_neg_half_add_mul_I_le
  obtain ⟨CW4, _, hW4⟩ := exists_norm_mellin_vertical_le hW hsupp (-1 / 2) 4
  set C₁ : ℝ := (2 * Real.pi)⁻¹ * (Cζ * CL * CW4 * Real.pi)
  set C₂ : ℝ := 20 * ‖mellin (fun x : ℝ ↦ (W x : ℂ)) 1‖
  refine ⟨C₁ + C₂ + 1, by positivity, fun {q} _ χ hq hprim {N} hN ↦ ?_⟩
  have hne : χ ≠ 1 := fun h ↦ by
    have hcond : χ.conductor = q := (isPrimitive_def χ).mp hprim
    rw [h, conductor_one] at hcond; omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hN_gt1 : 1 < N := lt_of_lt_of_le (by exact_mod_cast hq) hN
  have hN_pos : 0 < N := by linarith
  have h1N_pos : 0 < 1 / N := by positivity
  have h1N_le1 : 1 / N ≤ 1 := (div_le_one hN_pos).mpr hN_gt1.le
  set Φ : ℂ → ℂ := fun s ↦ mellin (fun x : ℝ ↦ (W x : ℂ)) s
  set c₀ : ℂ := χ.LFunction 1 * Φ 1
  set F : ℂ → ℂ := fun s ↦ riemannZeta s * χ.LFunction s * Φ s
  have h_sub := smoothedDivisorSum_sub_main_eq χ hq hprim hW hsupp hN
  have h_piece1 : ‖mellinInv (-1 / 2) F (1 / N)‖ ≤ C₁ * Real.sqrt q := by
    have hbd := norm_mellinInv_le (-1 / 2) F h1N_pos
    have h1N_rpow : (1 / N : ℝ) ^ (-(-1 / 2 : ℝ)) ≤ (Real.sqrt q)⁻¹ := by
      rw [show (-(-1 / 2 : ℝ) : ℝ) = 1 / 2 by norm_num, one_div, ← Real.sqrt_eq_rpow,
        Real.sqrt_inv]
      exact inv_anti₀ (Real.sqrt_pos.mpr hq_pos) (Real.sqrt_le_sqrt hN)
    have hint_le : (∫ t : ℝ, ‖F (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖) ≤
        Cζ * CL * CW4 * (q : ℝ) * Real.pi := by
      have hpt : ∀ t : ℝ,
          ‖F (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
            (Cζ * CL * CW4 * (q : ℝ)) * (1 + t ^ 2)⁻¹ := by
        intro t
        set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
        have h1 : ‖riemannZeta s‖ ≤ Cζ * (1 + |t|) := hζ t
        have h2 : ‖χ.LFunction s‖ ≤ CL * (q : ℝ) * (1 + |t|) := hL χ hprim hne t
        have h3 : ‖Φ s‖ ≤ CW4 * (1 + |t|) ^ (-4 : ℝ) := by
          rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg (by positivity),
            Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
          exact hW4 (-1 / 2) le_rfl t
        have hpow_comb : (1 + |t|) * (1 + |t|) * (1 + |t|) ^ (-4 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
          have h1t_pos : 0 < 1 + |t| := by positivity
          have hsq : (1 + |t|) * (1 + |t|) = (1 + |t|) ^ (2 : ℝ) := by norm_num; ring
          rw [hsq, ← Real.rpow_add h1t_pos, show (2 : ℝ) + -4 = -(2 : ℕ) by norm_num,
            Real.rpow_neg h1t_pos.le, Real.rpow_natCast]
          exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg t, sq_abs t])
        dsimp only [F]; rw [norm_mul, norm_mul]
        calc ‖riemannZeta s‖ * ‖χ.LFunction s‖ * ‖Φ s‖
            ≤ (Cζ * (1 + |t|)) * (CL * (q : ℝ) * (1 + |t|)) * (CW4 * (1 + |t|) ^ (-4 : ℝ)) := by
              gcongr
          _ = (Cζ * CL * CW4 * (q : ℝ)) * ((1 + |t|) * (1 + |t|) * (1 + |t|) ^ (-4 : ℝ)) := by
              ring
          _ ≤ (Cζ * CL * CW4 * (q : ℝ)) * (1 + t ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hpow_comb (by positivity)
      have hΦ_diff := differentiable_mellin_ofReal hW hsupp
      have hL_diff := differentiable_LFunction hne
      have hcont : Continuous (fun t : ℝ ↦ F (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) :=
        continuous_iff_continuousAt.mpr fun t ↦ by
          have hs1 : ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
            have hre := congrArg Complex.re h
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
              mul_one, sub_self, add_zero, one_re] at hre
            linarith
          exact (((differentiableAt_riemannZeta hs1).continuousAt.mul
            (hL_diff.continuous.continuousAt)).mul
            (hΦ_diff.continuous.continuousAt)).comp
            (f := fun u : ℝ ↦ ((-1 / 2 : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)
      have hv := (integrable_inv_one_add_sq.const_mul (Cζ * CL * CW4 * (q : ℝ))).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
      refine (integral_mono hv.norm (integrable_inv_one_add_sq.const_mul _) hpt).trans_eq ?_
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    have hsqrt_mul : (Real.sqrt q)⁻¹ * (q : ℝ) = Real.sqrt q :=
      (inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hq_pos).ne').mpr
        (Real.mul_self_sqrt hq_pos.le).symm
    calc ‖mellinInv (-1 / 2) F (1 / N)‖
        ≤ (2 * Real.pi)⁻¹ * (1 / N : ℝ) ^ (-(-1 / 2 : ℝ)) *
            ∫ t : ℝ, ‖F (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ := hbd
      _ ≤ (2 * Real.pi)⁻¹ * (Real.sqrt q)⁻¹ * (Cζ * CL * CW4 * (q : ℝ) * Real.pi) := by gcongr
      _ = C₁ * ((Real.sqrt q)⁻¹ * (q : ℝ)) := by dsimp only [C₁]; ring
      _ = C₁ * Real.sqrt q := by rw [hsqrt_mul]
  have hc₀_le : ‖c₀‖ ≤ 5 * ‖Φ 1‖ * Real.sqrt q := by
    have h1 := norm_LFunction_one_le_three_add_log χ hq hne
    have h2 := three_add_log_le_five_mul_sqrt hq.le
    dsimp only [c₀]; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)).trans_eq (by ring)
  have h_piece2 : ‖-(c₀ * mellinInv (-1 / 2) poleKernel (1 / N)) - c₀ * ((1 / N : ℝ) : ℂ)‖ ≤
      C₂ * Real.sqrt q := by
    have hm1 : ‖mellinInv (-1 / 2) poleKernel (1 / N)‖ ≤ 3 :=
      norm_mellinInv_poleKernel_neg_half_le h1N_pos h1N_le1
    have hm2 : ‖((1 / N : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg h1N_pos.le]; exact h1N_le1
    calc ‖-(c₀ * mellinInv (-1 / 2) poleKernel (1 / N)) - c₀ * ((1 / N : ℝ) : ℂ)‖
        ≤ ‖-(c₀ * mellinInv (-1 / 2) poleKernel (1 / N))‖ + ‖c₀ * ((1 / N : ℝ) : ℂ)‖ :=
          norm_sub_le _ _
      _ = ‖c₀‖ * ‖mellinInv (-1 / 2) poleKernel (1 / N)‖ + ‖c₀‖ * ‖((1 / N : ℝ) : ℂ)‖ := by
          rw [norm_neg, norm_mul c₀, norm_mul c₀]
      _ ≤ ‖c₀‖ * 3 + ‖c₀‖ * 1 := by gcongr
      _ = 4 * ‖c₀‖ := by ring
      _ ≤ 4 * (5 * ‖Φ 1‖ * Real.sqrt q) := mul_le_mul_of_nonneg_left hc₀_le (by norm_num)
      _ = C₂ * Real.sqrt q := by dsimp only [C₂, Φ]; ring
  rw [← mellin_ofReal_one hsupp, mul_right_comm]
  change ‖smoothedDivisorSum χ W N - c₀ * (N : ℂ)‖ ≤ (C₁ + C₂ + 1) * Real.sqrt q
  rw [h_sub]
  have h_rew :
      mellinInv (-1 / 2) F (1 / N) - c₀ * mellinInv (-1 / 2) poleKernel (1 / N) -
        c₀ * ((1 / N : ℝ) : ℂ) =
      mellinInv (-1 / 2) F (1 / N) +
        (-(c₀ * mellinInv (-1 / 2) poleKernel (1 / N)) - c₀ * ((1 / N : ℝ) : ℂ)) := by ring
  rw [h_rew]
  calc ‖_ + _‖ ≤ ‖mellinInv (-1 / 2) F (1 / N)‖ +
          ‖-(c₀ * mellinInv (-1 / 2) poleKernel (1 / N)) - c₀ * ((1 / N : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ C₁ * Real.sqrt q + C₂ * Real.sqrt q := add_le_add h_piece1 h_piece2
    _ ≤ (C₁ + C₂ + 1) * Real.sqrt q := by nlinarith [Real.sqrt_nonneg q]

/-- Companion form of `DirichletCharacter.exists_norm_smoothedDivisorSum_sub_le` expressing the
main term via the zero-frequency Fourier transform `𝓕 (fun x : ℝ ↦ (W x : ℂ)) 0`. -/
theorem exists_norm_smoothedDivisorSum_sub_fourier_zero_le
    {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (hsupp : Function.support W ⊆ Set.Icc (1 / 2) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      1 < q → χ.IsPrimitive → ∀ {N : ℝ}, (q : ℝ) ≤ N →
        ‖smoothedDivisorSum χ W N -
            χ.LFunction 1 * (N : ℂ) * 𝓕 (fun x : ℝ ↦ (W x : ℂ)) 0‖ ≤
          C * Real.sqrt q := by
  simpa only [fourier_ofReal_zero] using exists_norm_smoothedDivisorSum_sub_le hW hsupp

/-! ### Section 3: Non-vacuity and sharpness witnesses -/

private noncomputable def bumpWeightAux : ContDiffBump (3 / 4 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private noncomputable def bumpWeightIccHalfOne : ℝ → ℝ := bumpWeightAux

private lemma contDiff_bumpWeightIccHalfOne : ContDiff ℝ ∞ bumpWeightIccHalfOne :=
  bumpWeightAux.contDiff

private lemma support_bumpWeightIccHalfOne :
    Function.support bumpWeightIccHalfOne ⊆ Set.Icc (1 / 2) 1 := by
  change Function.support (bumpWeightAux : ℝ → ℝ) ⊆ Set.Icc (1 / 2) 1
  rw [bumpWeightAux.support_eq, Real.ball_eq_Ioo]
  intro t ht; rw [Set.mem_Ioo] at ht
  change 3 / 4 - 1 / 4 < t ∧ t < 3 / 4 + 1 / 4 at ht
  exact ⟨by linarith, by linarith⟩

private lemma bumpWeightIccHalfOne_nonneg (x : ℝ) : 0 ≤ bumpWeightIccHalfOne x :=
  bumpWeightAux.nonneg' x

private lemma bumpWeightIccHalfOne_eq_one_of_mem_Icc {x : ℝ} (hx1 : 5 / 8 ≤ x) (hx2 : x ≤ 7 / 8) :
    bumpWeightIccHalfOne x = 1 := by
  refine bumpWeightAux.one_of_mem_closedBall ?_
  rw [Real.closedBall_eq_Icc]
  change 3 / 4 - 1 / 8 ≤ x ∧ x ≤ 3 / 4 + 1 / 8
  exact ⟨by linarith, by linarith⟩

private lemma bumpWeightIccHalfOne_eq_zero_of_notMem_Ioo {x : ℝ}
    (hx : x ≤ 1 / 2 ∨ 1 ≤ x) : bumpWeightIccHalfOne x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (bumpWeightAux : ℝ → ℝ) := Function.mem_support.mpr hne
  rw [bumpWeightAux.support_eq, Real.ball_eq_Ioo, Set.mem_Ioo] at hmem
  change 3 / 4 - 1 / 4 < x ∧ x < 3 / 4 + 1 / 4 at hmem
  rcases hx with h | h <;> linarith

private lemma integral_bumpWeightIccHalfOne_pos :
    0 < ∫ x : ℝ, bumpWeightIccHalfOne x := by
  have h_sch : Integrable bumpWeightIccHalfOne :=
    (bumpWeightAux.hasCompactSupport.toSchwartzMap bumpWeightAux.contDiff).integrable
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg bumpWeightIccHalfOne_nonneg h_sch]
  have hne : bumpWeightIccHalfOne (3 / 4) ≠ 0 := by
    rw [bumpWeightIccHalfOne_eq_one_of_mem_Icc (by norm_num) (by norm_num)]; exact one_ne_zero
  exact bumpWeightAux.continuous.isOpen_support.measure_pos volume
    ⟨3 / 4, Function.mem_support.mpr hne⟩

/-- Positive non-vacuity witness at `q = 3, N = 3` (and `N = 4`): for the primitive quadratic
character `χ` modulo `3` and the smooth dyadic bump weight `W = bumpWeightIccHalfOne` supported in
`[1 / 2, 1]`, `1 < 3`, `χ.IsPrimitive`, `(3 : ℝ) ≤ 3`, the main term is nonzero (`χ.LFunction 1 ≠ 0`
and `∫ x, W x > 0`), the asymptotic bound holds at `(q = 3, N = 3)`, and `smoothedDivisorSum χ W 4
= 1 ≠ 0`. -/
theorem exists_primitive_mod_three_smoothedDivisorSum_witness :
    ∃ (χ : DirichletCharacter ℂ 3) (W : ℝ → ℝ),
      χ.IsPrimitive ∧ ContDiff ℝ ∞ W ∧ Function.support W ⊆ Set.Icc (1 / 2) 1 ∧
      0 < ∫ x : ℝ, W x ∧ χ.LFunction 1 ≠ 0 ∧
      smoothedDivisorSum χ W 3 = 0 ∧ smoothedDivisorSum χ W 4 = 1 ∧
      ∃ C : ℝ, 0 < C ∧
        ‖smoothedDivisorSum χ W 3 - χ.LFunction 1 * (3 : ℂ) * ((∫ x : ℝ, W x : ℝ) : ℂ)‖ ≤
          C * Real.sqrt 3 := by
  obtain ⟨χ, hprim, _, hodd, _, _⟩ := witness_primitive_quadratic_neg_three
  have hne : χ ≠ 1 := fun h ↦ by
    have h1 : (1 : DirichletCharacter ℂ 3) (-1) = 1 := MulChar.one_apply (by decide)
    rw [← h] at h1
    exact absurd (h1.symm.trans hodd) (by norm_num)
  have hL1 : χ.LFunction 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ) (s := 1) (Or.inl hne) (by norm_num)
  have hχ1 : χ (1 : ℕ) = 1 := by simp
  have hχ2 : χ (2 : ℕ) = -1 := by
    have hneg1 : (-1 : ZMod 3) = (2 : ℕ) := by decide
    rw [← hneg1]; exact hodd
  have hχ3 : χ (3 : ℕ) = 0 := by
    have h0 : ((3 : ℕ) : ZMod 3) = 0 := by decide
    rw [h0]; exact χ.map_zero' (by decide)
  have hsum3 : smoothedDivisorSum χ bumpWeightIccHalfOne 3 = 0 := by
    rw [smoothedDivisorSum_eq_sum_Icc χ support_bumpWeightIccHalfOne (by norm_num),
      show ⌊(3 : ℝ)⌋₊ = 3 by norm_num, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    push_cast
    have hw1 : bumpWeightIccHalfOne (1 / 3) = 0 :=
      bumpWeightIccHalfOne_eq_zero_of_notMem_Ioo (Or.inl (by norm_num))
    have hw3 : bumpWeightIccHalfOne (3 / 3) = 0 :=
      bumpWeightIccHalfOne_eq_zero_of_notMem_Ioo (Or.inr (by norm_num))
    have hd2 : ∑ d ∈ (2 : ℕ).divisors, χ d = 0 := by
      rw [show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide), hχ1, hχ2]; ring
    rw [hw1, hw3, hd2]; simp
  have hsum4 : smoothedDivisorSum χ bumpWeightIccHalfOne 4 = 1 := by
    rw [smoothedDivisorSum_eq_sum_Icc χ support_bumpWeightIccHalfOne (by norm_num),
      show ⌊(4 : ℝ)⌋₊ = 4 by norm_num, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    push_cast
    have hw1 : bumpWeightIccHalfOne (1 / 4) = 0 :=
      bumpWeightIccHalfOne_eq_zero_of_notMem_Ioo (Or.inl (by norm_num))
    have hw2 : bumpWeightIccHalfOne (2 / 4) = 0 :=
      bumpWeightIccHalfOne_eq_zero_of_notMem_Ioo (Or.inl (by norm_num))
    have hw3 : bumpWeightIccHalfOne (3 / 4) = 1 :=
      bumpWeightIccHalfOne_eq_one_of_mem_Icc (by norm_num) (by norm_num)
    have hw4 : bumpWeightIccHalfOne (4 / 4) = 0 :=
      bumpWeightIccHalfOne_eq_zero_of_notMem_Ioo (Or.inr (by norm_num))
    have hd3 : ∑ d ∈ (3 : ℕ).divisors, χ d = 1 := by
      rw [show (3 : ℕ).divisors = {1, 3} by decide, Finset.sum_pair (by decide), hχ1, hχ3,
        add_zero]
    rw [hw1, hw2, hw3, hw4, hd3]; simp
  obtain ⟨C, hC, hbd⟩ := exists_norm_smoothedDivisorSum_sub_le
    contDiff_bumpWeightIccHalfOne support_bumpWeightIccHalfOne
  exact ⟨χ, bumpWeightIccHalfOne, hprim, contDiff_bumpWeightIccHalfOne,
    support_bumpWeightIccHalfOne, integral_bumpWeightIccHalfOne_pos, hL1, hsum3, hsum4, C, hC,
    hbd χ (by decide) hprim (by norm_num)⟩

/-- Sharpness witness at `q = 1, χ = 1`: the principal character modulo `1` is primitive
(`χ.IsPrimitive`), yet for `W = bumpWeightIccHalfOne` (`ContDiff ℝ ∞ W`, `support W ⊆ [1 / 2, 1]`),
`smoothedDivisorSum χ W N` grows faster than any linear multiple of `N`, so `1 < q` (`χ ≠ 1`)
cannot be omitted from `DirichletCharacter.exists_norm_smoothedDivisorSum_sub_le`. -/
theorem not_exists_norm_smoothedDivisorSum_sub_le_level_one :
    ∃ W : ℝ → ℝ, ContDiff ℝ ∞ W ∧ Function.support W ⊆ Set.Icc (1 / 2) 1 ∧
      (1 : DirichletCharacter ℂ 1).IsPrimitive ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ {N : ℝ}, (1 : ℝ) ≤ N →
        ‖smoothedDivisorSum (1 : DirichletCharacter ℂ 1) W N -
            (1 : DirichletCharacter ℂ 1).LFunction 1 * (N : ℂ) *
              ((∫ x : ℝ, W x : ℝ) : ℂ)‖ ≤
          C * Real.sqrt 1 := by
  refine ⟨bumpWeightIccHalfOne, contDiff_bumpWeightIccHalfOne, support_bumpWeightIccHalfOne,
    isPrimitive_one_level_one, ?_⟩
  rintro ⟨C, hC, hbd⟩
  set χ₁ : DirichletCharacter ℂ 1 := 1
  set c₀ : ℂ := χ₁.LFunction 1 * ((∫ x : ℝ, bumpWeightIccHalfOne x : ℝ) : ℂ)
  set M : ℝ := 4 * (‖c₀‖ + C + 2) + 1
  set K : ℕ := ⌈Real.exp M⌉₊ + 1
  have hK_pos : 1 ≤ K := by omega
  have h_harm : M ≤ ∑ d ∈ Finset.Icc 1 K, (d : ℝ)⁻¹ := by
    have h1 : Real.exp M ≤ (K : ℝ) := by
      have hceil : Real.exp M ≤ (⌈Real.exp M⌉₊ : ℝ) := Nat.le_ceil _
      have hk : (K : ℝ) = (⌈Real.exp M⌉₊ : ℝ) + 1 := by simp [K]
      linarith
    have h2 : M ≤ Real.log ((K + 1 : ℕ) : ℝ) := by
      rw [← Real.log_exp M]; refine Real.log_le_log (Real.exp_pos M) ?_; push_cast; linarith
    have h3 := log_add_one_le_harmonic K
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h3
    simp only [Rat.cast_inv, Rat.cast_natCast] at h3
    exact h2.trans h3
  set N_nat : ℕ := 8 * K
  set N : ℝ := (N_nat : ℝ)
  have hN1_nat : 1 ≤ N_nat := by omega
  have hN1 : (1 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hN1_nat
  have hN_pos : 0 < N := by linarith
  have h_sum_eq : smoothedDivisorSum χ₁ bumpWeightIccHalfOne N =
      ∑ n ∈ Finset.Icc 1 N_nat,
        (((n.divisors.card : ℝ) * bumpWeightIccHalfOne ((n : ℝ) / N) : ℝ) : ℂ) := by
    rw [smoothedDivisorSum_eq_sum_Icc χ₁ support_bumpWeightIccHalfOne hN_pos, Nat.floor_natCast]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hd : ∑ d ∈ n.divisors, χ₁ d = (n.divisors.card : ℂ) := by
      have h1 : ∀ d : ℕ, χ₁ d = 1 := fun d ↦ MulChar.one_apply (isUnit_of_subsingleton _)
      simp [h1]
    rw [hd]; push_cast; rfl
  have h_re_ge : (smoothedDivisorSum χ₁ bumpWeightIccHalfOne N).re ≥
      ∑ d ∈ Finset.Icc 1 K,
        ∑ m ∈ Finset.Icc ((5 * K) / d + 1) ((7 * K) / d), (1 : ℝ) := by
    rw [h_sum_eq, Complex.re_sum]
    simp only [Complex.ofReal_re]
    have h_swap :
        (∑ n ∈ Finset.Icc 1 N_nat, (n.divisors.card : ℝ) * bumpWeightIccHalfOne ((n : ℝ) / N)) =
        ∑ d ∈ Finset.Icc 1 N_nat,
          ∑ m ∈ Finset.Icc 1 (N_nat / d),
            bumpWeightIccHalfOne (((m * d : ℕ) : ℝ) / N) := by
      have h_inner : ∀ n ∈ Finset.Icc 1 N_nat,
          (n.divisors.card : ℝ) * bumpWeightIccHalfOne ((n : ℝ) / N) =
          ∑ d ∈ Finset.Icc 1 N_nat,
            if d ∣ n then bumpWeightIccHalfOne ((n : ℝ) / N) else 0 := by
        intro n hn
        have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
        have hn_le : n ≤ N_nat := (Finset.mem_Icc.mp hn).2
        have hcard_eq : n.divisors.card = ((Finset.Icc 1 N_nat).filter (· ∣ n)).card := by
          congr 1; ext d
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨fun ⟨hd_dvd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd_dvd hn_pos,
            (Nat.le_of_dvd hn_pos hd_dvd).trans hn_le⟩, hd_dvd⟩,
            fun ⟨⟨_, _⟩, hd_dvd⟩ ↦ ⟨hd_dvd, hn_pos.ne'⟩⟩
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_eq]
      rw [Finset.sum_congr rfl h_inner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
      rw [← Finset.sum_filter]
      have himg : (Finset.Icc 1 N_nat).filter (d ∣ ·) =
          (Finset.Icc 1 (N_nat / d)).image (· * d) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hn1, hnN⟩, ⟨m, rfl⟩⟩
          have hm1 : 1 ≤ m := by rcases eq_or_ne m 0 with rfl | _ <;> simp_all; omega
          exact ⟨m, ⟨hm1, (Nat.le_div_iff_mul_le hd_pos).mpr (mul_comm m d ▸ hnN)⟩, mul_comm m d⟩
        · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos hm1 hd_pos, (Nat.le_div_iff_mul_le hd_pos).mp hmN⟩, dvd_mul_left d m⟩
      rw [himg, Finset.sum_image]
      intro a _ b _ hab
      exact mul_right_cancel₀ hd_pos.ne' hab
    rw [h_swap]
    have hK_sub : Finset.Icc 1 K ⊆ Finset.Icc 1 N_nat := fun d hd ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, by
        have := (Finset.mem_Icc.mp hd).2; change d ≤ 8 * K; omega⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hK_sub fun d _ _ ↦
      Finset.sum_nonneg fun m _ ↦ bumpWeightIccHalfOne_nonneg _).trans' ?_
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hd_le : d ≤ K := (Finset.mem_Icc.mp hd).2
    have hm_sub : Finset.Icc ((5 * K) / d + 1) ((7 * K) / d) ⊆ Finset.Icc 1 (N_nat / d) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      have h78 : 7 * K ≤ N_nat := by change 7 * K ≤ 8 * K; omega
      exact Finset.mem_Icc.mpr
        ⟨(Nat.le_add_left 1 _).trans hm1, hm2.trans (Nat.div_le_div_right h78)⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hm_sub fun m _ _ ↦
      bumpWeightIccHalfOne_nonneg _).trans' ?_
    refine Finset.sum_le_sum fun m hm ↦ ?_
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have h_lo_nat : 5 * K ≤ m * d := by
      have h1 : 5 * K < ((5 * K) / d + 1) * d := by
        simpa [mul_comm] using Nat.lt_mul_div_succ (5 * K) hd_pos
      have h2 : ((5 * K) / d + 1) * d ≤ m * d := Nat.mul_le_mul_right d hm1
      omega
    have h_hi_nat : m * d ≤ 7 * K :=
      (Nat.mul_le_mul_right d hm2).trans (Nat.div_mul_le_self (7 * K) d)
    have hN_eq : N = 8 * (K : ℝ) := by simp [N, N_nat]
    have h_lo_real : 5 / 8 ≤ (((m * d : ℕ) : ℝ) / N) := by
      rw [le_div_iff₀ hN_pos]
      have hcast : (5 * K : ℝ) ≤ ((m * d : ℕ) : ℝ) := by exact_mod_cast h_lo_nat
      linarith
    have h_hi_real : (((m * d : ℕ) : ℝ) / N) ≤ 7 / 8 := by
      rw [div_le_iff₀ hN_pos]
      have hcast : ((m * d : ℕ) : ℝ) ≤ 7 * K := by exact_mod_cast h_hi_nat
      linarith
    rw [bumpWeightIccHalfOne_eq_one_of_mem_Icc h_lo_real h_hi_real]
  have hN4_eq : N / 4 = 2 * (K : ℝ) := by simp [N, N_nat]; ring
  have h_inner_sum :
      (∑ d ∈ Finset.Icc 1 K,
        ∑ m ∈ Finset.Icc ((5 * K) / d + 1) ((7 * K) / d), (1 : ℝ)) ≥
      (N / 4) * (∑ d ∈ Finset.Icc 1 K, (d : ℝ)⁻¹) - N / 4 := by
    have hterm : ∀ d ∈ Finset.Icc 1 K,
        (2 * K : ℝ) * (d : ℝ)⁻¹ - 2 ≤
          ∑ m ∈ Finset.Icc ((5 * K) / d + 1) ((7 * K) / d), (1 : ℝ) := by
      intro d hd
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
      have h57 : (5 * K) / d ≤ (7 * K) / d := Nat.div_le_div_right (by omega)
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have hcard_eq : (7 * K) / d + 1 - ((5 * K) / d + 1) = (7 * K) / d - (5 * K) / d := by omega
      rw [hcard_eq, Nat.cast_sub h57]
      have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have h_hi_gt : (7 * K : ℝ) * (d : ℝ)⁻¹ - 1 < (((7 * K) / d : ℕ) : ℝ) := by
        rw [← div_eq_mul_inv, sub_lt_iff_lt_add, div_lt_iff₀ hd_real_pos]
        have hlt_r : ((7 * K : ℕ) : ℝ) < ((((7 * K) / d + 1) * d : ℕ) : ℝ) :=
          Nat.cast_lt.mpr (by simpa [mul_comm] using Nat.lt_mul_div_succ (7 * K) hd_pos)
        push_cast at hlt_r
        linarith
      have h_lo_le : (((5 * K) / d : ℕ) : ℝ) ≤ (5 * K : ℝ) * (d : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hd_real_pos]
        exact_mod_cast Nat.div_mul_le_self (5 * K) d
      linarith
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, ← hN4_eq] at hsum_le
    linarith
  have h_lower : ‖c₀‖ * N + C + 1 ≤ (smoothedDivisorSum χ₁ bumpWeightIccHalfOne N).re := by
    have hN4 : (N / 4) * M ≤ (N / 4) * (∑ d ∈ Finset.Icc 1 K, (d : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left h_harm (by positivity)
    have hM_expand : (N / 4) * M - N / 4 = ‖c₀‖ * N + C * N + 2 * N := by
      dsimp only [M]; ring
    have hCN : C ≤ C * N := le_mul_of_one_le_right hC.le hN1
    linarith
  have h_upper := hbd hN1
  rw [Real.sqrt_one, mul_one] at h_upper
  have hcN : χ₁.LFunction 1 * (N : ℂ) * ((∫ x : ℝ, bumpWeightIccHalfOne x : ℝ) : ℂ) =
      c₀ * (N : ℂ) := by
    dsimp only [c₀]; ring
  rw [hcN] at h_upper
  have h_tri : (smoothedDivisorSum χ₁ bumpWeightIccHalfOne N).re - ‖c₀‖ * N ≤
      ‖smoothedDivisorSum χ₁ bumpWeightIccHalfOne N - c₀ * (N : ℂ)‖ := by
    have h1 : (smoothedDivisorSum χ₁ bumpWeightIccHalfOne N).re ≤
        ‖smoothedDivisorSum χ₁ bumpWeightIccHalfOne N‖ := Complex.re_le_norm _
    have h2 : ‖smoothedDivisorSum χ₁ bumpWeightIccHalfOne N‖ - ‖c₀ * (N : ℂ)‖ ≤
        ‖smoothedDivisorSum χ₁ bumpWeightIccHalfOne N - c₀ * (N : ℂ)‖ := norm_sub_norm_le _ _
    have h3 : ‖c₀ * (N : ℂ)‖ = ‖c₀‖ * N := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hN_pos.le]
    linarith
  linarith

end DirichletCharacter
