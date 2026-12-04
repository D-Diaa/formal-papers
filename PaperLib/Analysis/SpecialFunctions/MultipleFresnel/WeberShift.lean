module

public import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Homotopy-by-FTC Shift Identity and Polynomial Bound for the Growing Weber Branch

This module proves the homotopy-by-FTC contour-shift identity for the growing Weber
parabolic-cylinder integral `Complex.weberH 1 α R`:
$$h_+(\alpha, R) = e^{-i R^2} \int_0^\infty \bigl((1 - i) R + x\bigr)^{-i \alpha} e^{-x^2 / 2}\,dx
  + (1 - i)^{1 - i \alpha} \int_0^R y^{-i \alpha} e^{i (y^2 - 2 R y)}\,dy,$$
and deduces the uniform polynomial bound `‖weberH 1 α R‖ ≤ 40 * exp (π / 8) * R ^ (1 / 4)` for
`‖α‖ ≤ 1 / 8` and `R ≥ 4`.

## Main declarations

- `Complex.weberH_pos_eq_shift`: homotopy-by-FTC decomposition of `weberH 1 α R`.
- `Complex.norm_weberH_pos_le`: uniform $O(R^{1/4})$ bound for `weberH 1 α R` on `‖α‖ ≤ 1/8`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Complex

/-! ### Elementary right half-plane bounds and Gaussian-tail integrability -/

private lemma norm_one_sub_I_le_two : ‖(1 - Complex.I : ℂ)‖ ≤ 2 := by
  have hsq : ‖(1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  nlinarith [norm_nonneg (1 - Complex.I : ℂ)]

private lemma norm_cpow_neg_I_mul_le {z α : ℂ} (hz : 0 < z.re) :
    ‖z ^ (-Complex.I * α)‖ ≤ ‖z‖ ^ α.im * Real.exp (Real.pi / 2 * ‖α‖) := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [Complex.norm_cpow_of_ne_zero hz_ne]
  have hre : (-Complex.I * α).re = α.im := by simp [Complex.mul_re]
  have him : (-Complex.I * α).im = -α.re := by simp [Complex.mul_im]
  rw [hre, him, div_eq_mul_inv, ← Real.exp_neg, show -(z.arg * -α.re) = z.arg * α.re by ring]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  have harg : |z.arg| ≤ Real.pi / 2 := by
    rw [abs_le]
    exact ⟨(Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz)).le,
      (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)).le⟩
  calc
    z.arg * α.re ≤ |z.arg * α.re| := le_abs_self _
    _ = |z.arg| * |α.re| := abs_mul _ _
    _ ≤ Real.pi / 2 * ‖α‖ :=
      mul_le_mul harg (Complex.abs_re_le_norm α) (abs_nonneg _) (by positivity)

private lemma norm_one_sub_I_mul_add_bounds (y x : ℝ) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    x ≤ ‖(1 - Complex.I) * (y : ℂ) + (x : ℂ)‖ ∧
    y ≤ ‖(1 - Complex.I) * (y : ℂ) + (x : ℂ)‖ ∧
    ‖(1 - Complex.I) * (y : ℂ) + (x : ℂ)‖ ≤ 2 * (y + x) := by
  have hre : ((1 - Complex.I) * (y : ℂ) + (x : ℂ)).re = y + x := by simp [Complex.mul_re]
  have h1 : y + x ≤ ‖(1 - Complex.I) * (y : ℂ) + (x : ℂ)‖ := by
    calc
      y + x = ((1 - Complex.I) * (y : ℂ) + (x : ℂ)).re := hre.symm
      _ ≤ |((1 - Complex.I) * (y : ℂ) + (x : ℂ)).re| := le_abs_self _
      _ ≤ ‖(1 - Complex.I) * (y : ℂ) + (x : ℂ)‖ := Complex.abs_re_le_norm _
  have h2 : ‖(1 - Complex.I) * (y : ℂ) + (x : ℂ)‖ ≤ 2 * (y + x) := by
    calc
      ‖(1 - Complex.I) * (y : ℂ) + (x : ℂ)‖
          ≤ ‖(1 - Complex.I) * (y : ℂ)‖ + ‖(x : ℂ)‖ := norm_add_le _ _
      _ = ‖(1 - Complex.I : ℂ)‖ * y + x := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy, Complex.norm_real,
              Real.norm_of_nonneg hx]
      _ ≤ 2 * y + x := by nlinarith [norm_one_sub_I_le_two]
      _ ≤ 2 * (y + x) := by linarith
  exact ⟨by linarith, by linarith, h2⟩

private lemma rpow_le_rpow_sum_of_bounds {r a b p q₁ q₂ : ℝ}
    (ha : 0 < a) (hr_lo : a ≤ r) (hr_hi : r ≤ b)
    (hq₁ : q₁ ≤ 0) (hq₂ : 0 ≤ q₂) (hp1 : q₁ ≤ p) (hp2 : p ≤ q₂) :
    r ^ p ≤ a ^ q₁ + b ^ q₂ := by
  have hr_pos : 0 < r := lt_of_lt_of_le ha hr_lo
  have hb_nn : 0 ≤ b := le_trans hr_pos.le hr_hi
  by_cases hr1 : r ≤ 1
  · have h1 := Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 hp1
    have h2 := Real.rpow_le_rpow_of_nonpos ha hr_lo hq₁
    linarith [Real.rpow_nonneg hb_nn q₂]
  · push Not at hr1
    have h1 := Real.rpow_le_rpow_of_exponent_le hr1.le hp2
    have h2 := Real.rpow_le_rpow hr_pos.le hr_hi hq₂
    linarith [Real.rpow_nonneg ha.le q₁]

private lemma shift_exponent_re (R y x : ℝ) :
    let z : ℂ := (1 - Complex.I) * (y : ℂ) + (x : ℂ)
    (-(z ^ 2 / 2) + (1 - Complex.I) * (R : ℂ) * z).re = -(x ^ 2 / 2) + (R - y) * x := by
  intro z
  have hz : -(z ^ 2 / 2) + (1 - Complex.I) * (R : ℂ) * z =
      ((-(x ^ 2 / 2) + (R - y) * x : ℝ) : ℂ) +
        ((y ^ 2 - 2 * R * y + (y - R) * x : ℝ) : ℂ) * Complex.I := by
    dsimp only [z]
    push_cast
    linear_combination (-(y : ℂ) ^ 2 / 2 + (R : ℂ) * (y : ℂ)) * Complex.I_sq
  rw [hz, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero]

private lemma integrableOn_rpow_exp_neg_half_sq_Ioi {p : ℝ} (hp : -1 < p) (b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ p * Real.exp (-(x ^ 2 / 2) + b * x)) (Ioi 0) volume := by
  have hG : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((p + 1) - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent (by linarith)
  have h1 : IntegrableOn (fun x : ℝ ↦ x ^ p * Real.exp (-x)) (Ioi 0) volume :=
    hG.congr_fun (fun u _ ↦ by ring_nf) measurableSet_Ioi
  set C : ℝ := Real.exp ((b + 1) ^ 2 / 2)
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p * Real.exp (-(x ^ 2 / 2) + b * x)) (Ioi 0) :=
    fun x hx ↦ ((Real.continuousAt_rpow_const x p (Or.inl (ne_of_gt hx))).mul
      (by fun_prop)).continuousWithinAt
  refine (h1.const_mul C).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [mem_Ioi] at hx
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)]
  have hexp : -(x ^ 2 / 2) + b * x ≤ (b + 1) ^ 2 / 2 - x := by
    nlinarith [sq_nonneg (x - (b + 1))]
  calc
    x ^ p * Real.exp (-(x ^ 2 / 2) + b * x)
        ≤ x ^ p * Real.exp ((b + 1) ^ 2 / 2 - x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg hx.le _)
    _ = C * (x ^ p * Real.exp (-x)) := by
          dsimp only [C]; rw [sub_eq_add_neg, Real.exp_add]; ring

private lemma integrableOn_poly_exp_neg_half_sq (A B C R : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (A + B * x + C * x ^ 2) * Real.exp (-(x ^ 2 / 2) + R * x))
      (Ioi 0) volume := by
  have h0 := (integrableOn_rpow_exp_neg_half_sq_Ioi (p := 0) (by norm_num) R).const_mul A
  have h1 := (integrableOn_rpow_exp_neg_half_sq_Ioi (p := 1) (by norm_num) R).const_mul B
  have h2 := (integrableOn_rpow_exp_neg_half_sq_Ioi (p := 2) (by norm_num) R).const_mul C
  have hsum : IntegrableOn (fun x : ℝ ↦
      A * (x ^ (0 : ℝ) * Real.exp (-(x ^ 2 / 2) + R * x)) +
      B * (x ^ (1 : ℝ) * Real.exp (-(x ^ 2 / 2) + R * x)) +
      C * (x ^ (2 : ℝ) * Real.exp (-(x ^ 2 / 2) + R * x))) (Ioi 0) volume :=
    (h0.add h1).add h2
  refine hsum.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_zero, Real.rpow_one, Real.rpow_two]; ring

/-! ### Homotopy-by-FTC shift identity for `weberH 1 α R` -/

private def shiftIntegrand (α : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  z ^ (-Complex.I * α) * Complex.exp (-(z ^ 2 / 2) + (1 - Complex.I) * (R : ℂ) * z)

private def shiftDeriv (α : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  ((-Complex.I * α) * z ^ (-1 - Complex.I * α) +
    (-z + (1 - Complex.I) * (R : ℂ)) * z ^ (-Complex.I * α)) *
      Complex.exp (-(z ^ 2 / 2) + (1 - Complex.I) * (R : ℂ) * z)

private lemma hasDerivAt_shiftIntegrand {α : ℂ} {R : ℝ} {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (shiftIntegrand α R) (shiftDeriv α R z) z := by
  have hcpow : HasDerivAt (fun w : ℂ ↦ w ^ (-Complex.I * α))
      ((-Complex.I * α) * z ^ (-1 - Complex.I * α)) z := by
    have h := (hasDerivAt_id z).cpow_const (c := -Complex.I * α) (Or.inl hz)
    refine h.congr_deriv ?_
    simp only [id_eq, mul_one, show -Complex.I * α - 1 = -1 - Complex.I * α by ring]
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(w ^ 2 / 2) + (1 - Complex.I) * (R : ℂ) * w))
      ((-z + (1 - Complex.I) * (R : ℂ)) *
        Complex.exp (-(z ^ 2 / 2) + (1 - Complex.I) * (R : ℂ) * z)) z := by
    have hpoly : HasDerivAt (fun w : ℂ ↦ -(w ^ 2 / 2) + (1 - Complex.I) * (R : ℂ) * w)
        (-z + (1 - Complex.I) * (R : ℂ)) z := by
      have h1 := (((hasDerivAt_id z).fun_pow 2).div_const 2).neg
      have h2 := (hasDerivAt_id z).const_mul ((1 - Complex.I) * (R : ℂ))
      refine (h1.fun_add h2).congr_deriv ?_
      simp only [id_eq]; ring
    exact ((Complex.hasDerivAt_exp _).comp z hpoly).congr_deriv (by ring)
  refine (hcpow.fun_mul hexp).congr_deriv ?_
  dsimp only [shiftDeriv]; ring

private lemma continuousAt_cpow_const_pos_re {z c : ℂ} (hz : 0 < z.re) :
    ContinuousAt (fun w : ℂ ↦ w ^ c) z :=
  ((hasDerivAt_id z).cpow_const (c := c) (Or.inl hz)).continuousAt

private lemma continuousAt_shiftDeriv {α : ℂ} {R : ℝ} {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt (shiftDeriv α R) z := by
  unfold shiftDeriv
  refine (((continuousAt_const.mul (continuousAt_cpow_const_pos_re hz)).add
    ((by fun_prop : ContinuousAt (fun w : ℂ ↦ -w + (1 - Complex.I) * (R : ℂ)) z).mul
      (continuousAt_cpow_const_pos_re hz))).mul (by fun_prop))

private lemma shiftIntegrand_diag_eq (α : ℂ) (R : ℝ) {y : ℝ} (hy : 0 < y) :
    -(1 - Complex.I) * shiftIntegrand α R ((1 - Complex.I) * (y : ℂ)) =
      -(1 - Complex.I) ^ (1 - Complex.I * α) *
        ((y : ℂ) ^ (-Complex.I * α) *
          Complex.exp (Complex.I * ((y : ℂ) ^ 2 - 2 * (R : ℂ) * (y : ℂ)))) := by
  have hpow : ((1 - Complex.I) * (y : ℂ)) ^ (-Complex.I * α) =
      (1 - Complex.I) ^ (-Complex.I * α) * (y : ℂ) ^ (-Complex.I * α) := by
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have h1m_ne : (1 - Complex.I : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; norm_num at this
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero h1m_ne hy_ne),
      Complex.cpow_def_of_ne_zero h1m_ne, Complex.cpow_def_of_ne_zero hy_ne,
      ← Complex.exp_add, ← add_mul]
    congr 2
    rw [Complex.log_mul h1m_ne hy_ne]
    rw [Complex.arg_ofReal_of_nonneg hy.le, add_zero]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have h1m : (1 - Complex.I : ℂ) ^ (1 - Complex.I * α) =
      (1 - Complex.I) * (1 - Complex.I) ^ (-Complex.I * α) := by
    rw [show (1 : ℂ) - Complex.I * α = 1 + (-Complex.I * α) by ring,
      Complex.cpow_add _ _ (by intro h; have := congrArg Complex.re h; norm_num at this),
      Complex.cpow_one]
  have hexp : -(((1 - Complex.I) * (y : ℂ)) ^ 2 / 2) +
        (1 - Complex.I) * (R : ℂ) * ((1 - Complex.I) * (y : ℂ)) =
      Complex.I * ((y : ℂ) ^ 2 - 2 * (R : ℂ) * (y : ℂ)) := by
    linear_combination (-(y : ℂ) ^ 2 / 2 + (R : ℂ) * (y : ℂ)) * Complex.I_sq
  dsimp only [shiftIntegrand]
  rw [hpow, h1m, hexp]; ring

private lemma norm_shiftIntegrand_le {α : ℂ} (hα : |α.im| < 1 / 2) {R y x : ℝ}
    (hy : 0 ≤ y) (hyR : y ≤ R) (hx : 0 < x) :
    ‖shiftIntegrand α R ((1 - Complex.I) * (y : ℂ) + (x : ℂ))‖ ≤
      Real.exp (Real.pi / 2 * ‖α‖) * (x ^ (-1 / 2 : ℝ) + 2 * (R + x)) *
        Real.exp (-(x ^ 2 / 2) + R * x) := by
  have hzre : 0 < ((1 - Complex.I) * (y : ℂ) + (x : ℂ)).re := by simp [Complex.mul_re]; linarith
  have hnb := norm_one_sub_I_mul_add_bounds y x hy hx.le
  have hlo : -1 / 2 ≤ α.im := by linarith [(abs_lt.mp hα).1]
  have hhi : α.im ≤ 1 := by linarith [(abs_lt.mp hα).2]
  have hr_pow : ‖(1 - Complex.I) * (y : ℂ) + (x : ℂ)‖ ^ α.im ≤ x ^ (-1 / 2 : ℝ) + 2 * (R + x) := by
    have h := rpow_le_rpow_sum_of_bounds (b := 2 * (R + x)) (p := α.im) (q₁ := -1 / 2) (q₂ := 1)
      hx hnb.1 (hnb.2.2.trans (by linarith)) (by norm_num) (by norm_num) hlo hhi
    simpa [Real.rpow_one] using h
  dsimp only [shiftIntegrand]
  rw [norm_mul, Complex.norm_exp, shift_exponent_re]
  have hcp := (norm_cpow_neg_I_mul_le (α := α) hzre).trans
    (mul_le_mul_of_nonneg_right hr_pow (Real.exp_pos _).le)
  have hexp : Real.exp (-(x ^ 2 / 2) + (R - y) * x) ≤ Real.exp (-(x ^ 2 / 2) + R * x) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [mul_comm _ (Real.exp (Real.pi / 2 * ‖α‖))] at hcp
  have hx_nn : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
  have hE_nn : 0 ≤ Real.exp (Real.pi / 2 * ‖α‖) := (Real.exp_pos _).le
  have hR_nn : 0 ≤ R := le_trans hy hyR
  exact mul_le_mul hcp hexp (Real.exp_pos _).le (by positivity)

private lemma hasDerivAt_shiftF {α : ℂ} (hα : |α.im| < 1 / 2) {R : ℝ} (hR : 0 < R)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt
      (fun u : ℝ ↦ ∫ x : ℝ in Ioi 0, shiftIntegrand α R ((1 - Complex.I) * (u : ℂ) + (x : ℂ)))
      (-(1 - Complex.I) * shiftIntegrand α R ((1 - Complex.I) * (y : ℂ))) y := by
  set Eα : ℝ := Real.exp (Real.pi / 2 * ‖α‖)
  set δ : ℝ := min (y / 2) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  set y_lo : ℝ := y - δ
  set y_hi : ℝ := y + δ
  have hy_lo_pos : 0 < y_lo := by have : δ ≤ y / 2 := min_le_left _ _; linarith
  have hy_hi_pos : 0 < y_hi := by linarith
  let G : ℝ → ℝ → ℂ := fun u x ↦ shiftIntegrand α R ((1 - Complex.I) * (u : ℂ) + (x : ℂ))
  let G' : ℝ → ℝ → ℂ := fun u x ↦
    (1 - Complex.I) * shiftDeriv α R ((1 - Complex.I) * (u : ℂ) + (x : ℂ))
  have hG_meas : ∀ u : ℝ, 0 < u → AEStronglyMeasurable (G u) (volume.restrict (Ioi 0)) := by
    intro u hu
    refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioi
    have hzre : 0 < ((1 - Complex.I) * (u : ℂ) + (x : ℂ)).re := by
      simp [Complex.mul_re]; linarith [mem_Ioi.mp hx]
    have hc : ContinuousAt (fun t : ℝ ↦ (1 - Complex.I) * (u : ℂ) + (t : ℂ)) x := by fun_prop
    exact (((hasDerivAt_shiftIntegrand hzre).continuousAt.comp (x := x) hc)).continuousWithinAt
  have hG'_meas : AEStronglyMeasurable (G' y) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioi
    have hzre : 0 < ((1 - Complex.I) * (y : ℂ) + (x : ℂ)).re := by
      simp [Complex.mul_re]; linarith [mem_Ioi.mp hx]
    have hc : ContinuousAt (fun t : ℝ ↦ (1 - Complex.I) * (y : ℂ) + (t : ℂ)) x := by fun_prop
    exact (continuousAt_const.mul
      ((continuousAt_shiftDeriv hzre).comp (x := x) hc)).continuousWithinAt
  have hα_lo : -1 / 2 ≤ α.im := by linarith [(abs_lt.mp hα).1]
  have hα_hi : α.im ≤ 1 := by linarith [(abs_lt.mp hα).2]
  have hG_int : ∀ u : ℝ, 0 < u → Integrable (G u) (volume.restrict (Ioi 0)) := by
    intro u hu
    refine (integrableOn_poly_exp_neg_half_sq
      (Eα * (u ^ (-1 / 2 : ℝ) + 2 * u)) (2 * Eα) 0 R).mono' (hG_meas u hu) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    set z : ℂ := (1 - Complex.I) * (u : ℂ) + (x : ℂ)
    have hzre : 0 < z.re := by simp [z, Complex.mul_re]; linarith
    have hnb := norm_one_sub_I_mul_add_bounds u x hu.le hx.le
    have hr_pow : ‖z‖ ^ α.im ≤ u ^ (-1 / 2 : ℝ) + 2 * (u + x) := by
      simpa [Real.rpow_one] using rpow_le_rpow_sum_of_bounds (p := α.im) (q₁ := -1 / 2) (q₂ := 1)
        hu hnb.2.1 hnb.2.2 (by norm_num) (by norm_num) hα_lo hα_hi
    dsimp only [G, shiftIntegrand]
    rw [norm_mul, Complex.norm_exp, shift_exponent_re]
    have hcp := (norm_cpow_neg_I_mul_le (α := α) hzre).trans
      (mul_le_mul_of_nonneg_right hr_pow (Real.exp_pos _).le)
    have hexp : Real.exp (-(x ^ 2 / 2) + (R - u) * x) ≤ Real.exp (-(x ^ 2 / 2) + R * x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hu_nn : 0 ≤ u ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hu.le _
    have hE_nn : 0 ≤ Eα := (Real.exp_pos _).le
    have hmul := mul_le_mul hcp hexp (Real.exp_pos _).le (by positivity)
    refine hmul.trans_eq ?_; dsimp only [Eα]; ring
  set A0 : ℝ := 2 * Eα * (‖α‖ * (y_lo ^ (-3 / 2 : ℝ) + 2 * y_hi) +
    (2 * y_hi + 2 * R) * (y_lo ^ (-1 / 2 : ℝ) + 2 * y_hi))
  set B0 : ℝ := 2 * Eα * (2 * ‖α‖ + 2 * (y_lo ^ (-1 / 2 : ℝ) + 2 * y_hi) + 2 * (2 * y_hi + 2 * R))
  set C0 : ℝ := 8 * Eα
  let bound : ℝ → ℝ := fun x ↦ (A0 + B0 * x + C0 * x ^ 2) * Real.exp (-(x ^ 2 / 2) + R * x)
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    integrableOn_poly_exp_neg_half_sq A0 B0 C0 R
  have hG'_bound : ∀ u ∈ Metric.ball y δ, ∀ x : ℝ, 0 < x → ‖G' u x‖ ≤ bound x := by
    intro u hu x hx
    have hu_abs : |u - y| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    have hu_lo : y_lo ≤ u := by linarith [(abs_lt.mp hu_abs).1]
    have hu_hi : u ≤ y_hi := by linarith [(abs_lt.mp hu_abs).2]
    have hu_pos : 0 < u := lt_of_lt_of_le hy_lo_pos hu_lo
    set z : ℂ := (1 - Complex.I) * (u : ℂ) + (x : ℂ)
    have hzre : 0 < z.re := by simp [z, Complex.mul_re]; linarith
    have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hzre
    have hnb := norm_one_sub_I_mul_add_bounds u x hu_pos.le hx.le
    have hr_lo : y_lo ≤ ‖z‖ := le_trans hu_lo hnb.2.1
    have hr_hi : ‖z‖ ≤ 2 * (y_hi + x) := hnb.2.2.trans (by linarith)
    have hcp0 : ‖z ^ (-Complex.I * α)‖ ≤ Eα * (y_lo ^ (-1 / 2 : ℝ) + 2 * (y_hi + x)) := by
      have h := rpow_le_rpow_sum_of_bounds (p := α.im) (q₁ := -1 / 2) (q₂ := 1) hy_lo_pos hr_lo
        hr_hi (by norm_num) (by norm_num) hα_lo hα_hi
      rw [Real.rpow_one] at h
      refine (norm_cpow_neg_I_mul_le hzre).trans ?_
      rw [mul_comm _ Eα]
      exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    have hcp1 : ‖z ^ (-1 - Complex.I * α)‖ ≤ Eα * (y_lo ^ (-3 / 2 : ℝ) + 2 * (y_hi + x)) := by
      have hdiv : z ^ (-1 - Complex.I * α) = z⁻¹ * z ^ (-Complex.I * α) := by
        rw [show (-1 : ℂ) - Complex.I * α = -1 + (-Complex.I * α) by ring,
          Complex.cpow_add _ _ hz_ne, Complex.cpow_neg_one]
      rw [hdiv, norm_mul, norm_inv]
      refine (mul_le_mul_of_nonneg_left (norm_cpow_neg_I_mul_le hzre) (by positivity)).trans ?_
      have hr_inv : ‖z‖⁻¹ * ‖z‖ ^ α.im = ‖z‖ ^ (α.im - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add (norm_pos_iff.mpr hz_ne)]; ring_nf
      rw [← mul_assoc, hr_inv, mul_comm _ Eα]
      have h := rpow_le_rpow_sum_of_bounds (p := α.im - 1) (q₁ := -3 / 2) (q₂ := 1) hy_lo_pos hr_lo
        hr_hi (by norm_num) (by norm_num) (by linarith) (by linarith)
      rw [Real.rpow_one] at h
      exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    have hlin : ‖-z + (1 - Complex.I) * (R : ℂ)‖ ≤ 2 * (y_hi + x) + 2 * R := by
      calc
        ‖-z + (1 - Complex.I) * (R : ℂ)‖ ≤ ‖-z‖ + ‖(1 - Complex.I) * (R : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + ‖(1 - Complex.I : ℂ)‖ * R := by
              rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
        _ ≤ 2 * (y_hi + x) + 2 * R := by nlinarith [norm_one_sub_I_le_two]
    have hexp : ‖Complex.exp (-(z ^ 2 / 2) + (1 - Complex.I) * (R : ℂ) * z)‖ ≤
        Real.exp (-(x ^ 2 / 2) + R * x) := by
      rw [Complex.norm_exp, shift_exponent_re]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hE_nn : 0 ≤ Eα := (Real.exp_pos _).le
    have hy1_nn : 0 ≤ y_lo ^ (-3 / 2 : ℝ) := Real.rpow_nonneg hy_lo_pos.le _
    have hy2_nn : 0 ≤ y_lo ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hy_lo_pos.le _
    have hsum : ‖(-Complex.I * α) * z ^ (-1 - Complex.I * α) +
          (-z + (1 - Complex.I) * (R : ℂ)) * z ^ (-Complex.I * α)‖ ≤
        ‖α‖ * (Eα * (y_lo ^ (-3 / 2 : ℝ) + 2 * (y_hi + x))) +
          (2 * (y_hi + x) + 2 * R) * (Eα * (y_lo ^ (-1 / 2 : ℝ) + 2 * (y_hi + x))) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, show ‖-Complex.I * α‖ = ‖α‖ by simp]
        exact mul_le_mul_of_nonneg_left hcp1 (norm_nonneg _)
      · rw [norm_mul]
        exact mul_le_mul hlin hcp0 (norm_nonneg _) (by linarith)
    dsimp only [G', shiftDeriv, bound, A0, B0, C0]
    rw [norm_mul, norm_mul]
    have hstep1 := mul_le_mul hsum hexp (norm_nonneg _) (by positivity)
    have hstep2 := mul_le_mul norm_one_sub_I_le_two hstep1 (by positivity) (by norm_num)
    refine hstep2.trans_eq ?_; ring
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds y hδ_pos)
    (by
      filter_upwards [Metric.ball_mem_nhds y hδ_pos] with u hu
      have hu_abs : |u - y| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hu
      exact hG_meas u (by linarith [(abs_lt.mp hu_abs).1]))
    (hG_int y hy) hG'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u hu
      exact hG'_bound u hu x hx)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u hu
      have hu_abs : |u - y| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hu
      have hu_pos : 0 < u := by linarith [(abs_lt.mp hu_abs).1]
      have hzre : 0 < ((1 - Complex.I) * (u : ℂ) + (x : ℂ)).re := by
        simp [Complex.mul_re]; linarith [mem_Ioi.mp hx]
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 - Complex.I) * (t : ℂ) + (x : ℂ))
          (1 - Complex.I) u := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (1 - Complex.I)).add_const
          (x : ℂ)
      exact ((hasDerivAt_shiftIntegrand (α := α) (R := R) hzre).comp u hlin).congr_deriv
        (mul_comm _ _))
  have hFTC_x : ∫ x : ℝ in Ioi 0, G' y x =
      -(1 - Complex.I) * shiftIntegrand α R ((1 - Complex.I) * (y : ℂ)) := by
    let H : ℝ → ℂ := fun x ↦ (1 - Complex.I) * shiftIntegrand α R ((1 - Complex.I) * (y : ℂ) + x)
    have hH_cont : ContinuousWithinAt H (Ici 0) 0 := by
      have hzre : 0 < ((1 - Complex.I) * (y : ℂ) + (0 : ℂ)).re := by
        simpa [Complex.mul_re] using hy
      have hc : ContinuousAt (fun t : ℝ ↦ (1 - Complex.I) * (y : ℂ) + (t : ℂ)) 0 := by fun_prop
      exact (continuousAt_const.mul
        ((hasDerivAt_shiftIntegrand hzre).continuousAt.comp (x := (0 : ℝ)) hc)).continuousWithinAt
    have hH_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt H (G' y x) x := fun x hx ↦ by
      have hzre : 0 < ((1 - Complex.I) * (y : ℂ) + (x : ℂ)).re := by
        simp [Complex.mul_re]; linarith [mem_Ioi.mp hx]
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 - Complex.I) * (y : ℂ) + (t : ℂ)) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_add ((1 - Complex.I) * (y : ℂ))
      exact (((hasDerivAt_shiftIntegrand hzre).comp x hlin).const_mul (1 - Complex.I)).congr_deriv
        (by dsimp only [G']; ring)
    have hG'_int : IntegrableOn (G' y) (Ioi 0) volume :=
      hbound_int.mono' hG'_meas (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact hG'_bound y (Metric.mem_ball_self hδ_pos) x hx)
    have hH_top : Tendsto H atTop (𝓝 0) := by
      set C : ℝ := Real.exp ((R + 1) ^ 2 / 2)
      refine squeeze_zero_norm' (a := fun x : ℝ ↦
          (2 * Eα * C * (y ^ (-1 / 2 : ℝ) + 2 * y) + 4 * Eα * C * x) * Real.exp (-x)) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        set z : ℂ := (1 - Complex.I) * (y : ℂ) + (x : ℂ)
        have hzre : 0 < z.re := by simp [z, Complex.mul_re]; linarith
        have hnb := norm_one_sub_I_mul_add_bounds y x hy.le hx.le
        have hr_pow : ‖z‖ ^ α.im ≤ y ^ (-1 / 2 : ℝ) + 2 * (y + x) := by
          simpa [Real.rpow_one] using rpow_le_rpow_sum_of_bounds (p := α.im) (q₁ := -1 / 2)
            (q₂ := 1) hy hnb.2.1 hnb.2.2 (by norm_num) (by norm_num) hα_lo hα_hi
        have hcp : ‖z ^ (-Complex.I * α)‖ ≤ Eα * (y ^ (-1 / 2 : ℝ) + 2 * (y + x)) := by
          refine (norm_cpow_neg_I_mul_le hzre).trans ?_
          rw [mul_comm _ Eα]
          exact mul_le_mul_of_nonneg_left hr_pow (Real.exp_pos _).le
        have hexp : ‖Complex.exp (-(z ^ 2 / 2) + (1 - Complex.I) * (R : ℂ) * z)‖ ≤
            C * Real.exp (-x) := by
          rw [Complex.norm_exp, shift_exponent_re]
          have hq : -(x ^ 2 / 2) + (R - y) * x ≤ (R + 1) ^ 2 / 2 - x := by
            nlinarith [sq_nonneg (x - (R + 1))]
          calc
            Real.exp (-(x ^ 2 / 2) + (R - y) * x) ≤ Real.exp ((R + 1) ^ 2 / 2 - x) :=
              Real.exp_le_exp.mpr hq
            _ = C * Real.exp (-x) := by dsimp only [C]; rw [sub_eq_add_neg, Real.exp_add]
        dsimp only [H, shiftIntegrand]
        rw [norm_mul, norm_mul]
        have hy_nn : 0 ≤ y ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hy.le _
        have hE_nn : 0 ≤ Eα := (Real.exp_pos _).le
        have hC_nn : 0 ≤ C := (Real.exp_pos _).le
        have hm1 := mul_le_mul hcp hexp (norm_nonneg _) (by positivity)
        have hm2 := mul_le_mul norm_one_sub_I_le_two hm1 (by positivity) (by norm_num)
        refine hm2.trans_eq ?_; ring
      · have ht0 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        have ht1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
          simpa [Real.rpow_one] using
            tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) 1 zero_lt_one
        have hlin := (ht0.const_mul (2 * Eα * C * (y ^ (-1 / 2 : ℝ) + 2 * y))).add
          (ht1.const_mul (4 * Eα * C))
        simp only [mul_zero, add_zero] at hlin
        refine hlin.congr fun x ↦ ?_; ring
    have hres := integral_Ioi_of_hasDerivAt_of_tendsto hH_cont hH_deriv hG'_int hH_top
    simpa only [H, Complex.ofReal_zero, add_zero, zero_sub, neg_mul] using hres
  exact hdiff.2.congr_deriv hFTC_x

/-- **Homotopy-by-FTC shift identity** for the growing Weber branch `weberH 1 α R`:
for `R > 0` and `|α.im| < 1/2`,
`weberH 1 α R = exp (-i R^2) * ∫ x in Ioi 0, ((1-i)R + x)^{-iα} exp(-x^2/2) +`
`(1-i)^{1-iα} * ∫ y in 0..R, y^{-iα} exp(i(y^2 - 2Ry))`. -/
theorem weberH_pos_eq_shift {α : ℂ} (hα : |α.im| < 1 / 2) {R : ℝ} (hR : 0 < R) :
    weberH 1 α R =
      Complex.exp (-Complex.I * (R : ℂ) ^ 2) *
          (∫ x : ℝ in Ioi 0, ((1 - Complex.I) * (R : ℂ) + (x : ℂ)) ^ (-Complex.I * α) *
            Complex.exp (-((x : ℂ) ^ 2 / 2))) +
        (1 - Complex.I) ^ (1 - Complex.I * α) *
          ∫ y in (0 : ℝ)..R, (y : ℂ) ^ (-Complex.I * α) *
            Complex.exp (Complex.I * ((y : ℂ) ^ 2 - 2 * (R : ℂ) * (y : ℂ))) := by
  let F : ℝ → ℂ := fun y ↦
    ∫ x : ℝ in Ioi 0, shiftIntegrand α R ((1 - Complex.I) * (y : ℂ) + (x : ℂ))
  set Eα : ℝ := Real.exp (Real.pi / 2 * ‖α‖)
  have hdom_F_int : IntegrableOn (fun x : ℝ ↦
      Eα * (x ^ (-1 / 2 : ℝ) + 2 * (R + x)) * Real.exp (-(x ^ 2 / 2) + R * x)) (Ioi 0) volume := by
    have h1 := (integrableOn_rpow_exp_neg_half_sq_Ioi (p := -1 / 2) (by norm_num) R).const_mul Eα
    have h2 := integrableOn_poly_exp_neg_half_sq (2 * Eα * R) (2 * Eα) 0 R
    have hsum : IntegrableOn (fun x : ℝ ↦
        Eα * (x ^ (-1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2) + R * x)) +
        (2 * Eα * R + 2 * Eα * x + 0 * x ^ 2) * Real.exp (-(x ^ 2 / 2) + R * x))
        (Ioi 0) volume := h1.add h2
    refine hsum.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    ring
  have hF_cont0 : ContinuousWithinAt F (Icc 0 R) 0 := by
    change Tendsto F (𝓝[Icc 0 R] 0) (𝓝 (F 0))
    have hF0_rw : F 0 = ∫ x : ℝ in Ioi 0, shiftIntegrand α R (x : ℂ) := by
      dsimp only [F]; simp
    rw [hF0_rw]
    exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun y (x : ℝ) ↦ shiftIntegrand α R ((1 - Complex.I) * (y : ℂ) + (x : ℂ)))
      (f := fun (x : ℝ) ↦ shiftIntegrand α R (x : ℂ))
      (l := 𝓝[Icc 0 R] 0)
      (bound := fun x : ℝ ↦ Eα * (x ^ (-1 / 2 : ℝ) + 2 * (R + x)) *
        Real.exp (-(x ^ 2 / 2) + R * x))
      (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioi
        have hzre : 0 < ((1 - Complex.I) * (y : ℂ) + (x : ℂ)).re := by
          simp [Complex.mul_re]; linarith [hy.1, mem_Ioi.mp hx]
        have hc : ContinuousAt (fun t : ℝ ↦ (1 - Complex.I) * (y : ℂ) + (t : ℂ)) x := by fun_prop
        exact ((hasDerivAt_shiftIntegrand hzre).continuousAt.comp (x := x) hc).continuousWithinAt)
      (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact norm_shiftIntegrand_le hα hy.1 hy.2 hx)
      hdom_F_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hzre : 0 < ((1 - Complex.I) * (0 : ℂ) + (x : ℂ)).re := by simp [mem_Ioi.mp hx]
        have hc : ContinuousAt (fun y : ℝ ↦ (1 - Complex.I) * (y : ℂ) + (x : ℂ)) 0 := by fun_prop
        have ht := ((hasDerivAt_shiftIntegrand (α := α) (R := R) hzre).continuousAt.comp
          (x := (0 : ℝ)) hc).tendsto
        simpa [Function.comp_def] using ht.mono_left nhdsWithin_le_nhds)
  have hF_contOn : ContinuousOn F (Icc 0 R) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · exact hF_cont0
    · exact (hasDerivAt_shiftF hα hR hy_pos).continuousAt.continuousWithinAt
  have hF'_int : IntervalIntegrable
      (fun y : ℝ ↦ -(1 - Complex.I) * shiftIntegrand α R ((1 - Complex.I) * (y : ℂ)))
      volume 0 R := by
    have hcp : IntervalIntegrable (fun y : ℝ ↦ (y : ℂ) ^ (-Complex.I * α) *
        Complex.exp (Complex.I * ((y : ℂ) ^ 2 - 2 * (R : ℂ) * (y : ℂ)))) volume 0 R := by
      have hreal : IntervalIntegrable (fun y : ℝ ↦ y ^ α.im) volume 0 R :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith [(abs_lt.mp hα).1])
      refine hreal.mono_fun' ?_ ?_
      · rw [uIoc_of_le hR.le]
        refine ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) measurableSet_Ioc
        exact ((Complex.continuousAt_ofReal_cpow_const y _ (Or.inr (ne_of_gt hy.1))).mul
          (by fun_prop)).continuousWithinAt
      · rw [uIoc_of_le hR.le]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy.1,
          show (-Complex.I * α).re = α.im by simp [Complex.mul_re],
          show Complex.I * ((y : ℂ) ^ 2 - 2 * (R : ℂ) * (y : ℂ)) =
            ((y ^ 2 - 2 * R * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    refine (hcp.const_mul (-(1 - Complex.I) ^ (1 - Complex.I * α))).congr ?_
    rw [uIoc_of_le hR.le]
    intro y hy
    exact (shiftIntegrand_diag_eq α R hy.1).symm
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hF_contOn
    (fun y hy ↦ hasDerivAt_shiftF hα hR hy.1) hF'_int
  have hF0 : F 0 = weberH 1 α R := by
    dsimp only [F, shiftIntegrand]
    rw [weberH_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [Complex.ofReal_zero, mul_zero, zero_add, Complex.ofReal_one, one_mul]
  have hFR : F R = Complex.exp (-Complex.I * (R : ℂ) ^ 2) *
      (∫ x : ℝ in Ioi 0, ((1 - Complex.I) * (R : ℂ) + (x : ℂ)) ^ (-Complex.I * α) *
        Complex.exp (-((x : ℂ) ^ 2 / 2))) := by
    dsimp only [F, shiftIntegrand]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hexp : -(((1 - Complex.I) * (R : ℂ) + (x : ℂ)) ^ 2 / 2) +
          (1 - Complex.I) * (R : ℂ) * ((1 - Complex.I) * (R : ℂ) + (x : ℂ)) =
        -Complex.I * (R : ℂ) ^ 2 + -((x : ℂ) ^ 2 / 2) := by
      linear_combination ((R : ℂ) ^ 2 / 2) * Complex.I_sq
    rw [hexp, Complex.exp_add]; ring
  have hint_eq : ∫ y in (0 : ℝ)..R,
        -(1 - Complex.I) * shiftIntegrand α R ((1 - Complex.I) * (y : ℂ)) =
      -(1 - Complex.I) ^ (1 - Complex.I * α) *
        ∫ y in (0 : ℝ)..R, (y : ℂ) ^ (-Complex.I * α) *
          Complex.exp (Complex.I * ((y : ℂ) ^ 2 - 2 * (R : ℂ) * (y : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy
    rw [uIoc_of_le hR.le] at hy
    exact shiftIntegrand_diag_eq α R hy.1
  rw [hF0, hFR, hint_eq] at hFTC
  linear_combination hFTC

/-! ### Uniform polynomial growth bound for `weberH 1 α R` -/

private lemma norm_oscillatory_integral_le {α : ℂ} (hα : ‖α‖ ≤ 1 / 8) {R : ℝ} (hR : 4 ≤ R) :
    ‖∫ y in (0 : ℝ)..R, (y : ℂ) ^ (-Complex.I * α) *
        Complex.exp (Complex.I * ((y : ℂ) ^ 2 - 2 * (R : ℂ) * (y : ℂ)))‖ ≤
      12 * R ^ (1 / 4 : ℝ) := by
  have hα_im_le : |α.im| ≤ 1 / 8 := (Complex.abs_im_le_norm α).trans hα
  have hα_lo : -1 / 8 ≤ α.im := by linarith [(abs_le.mp hα_im_le).1]
  have hα_hi : α.im ≤ 1 / 8 := (abs_le.mp hα_im_le).2
  have hR_pos : 0 < R := by linarith
  let f : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (-Complex.I * α) *
    Complex.exp (Complex.I * ((y : ℂ) ^ 2 - 2 * (R : ℂ) * (y : ℂ)))
  have hf_norm : ∀ {y : ℝ}, 0 < y → ‖f y‖ = y ^ α.im := fun {y} hy ↦ by
    dsimp only [f]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
      show (-Complex.I * α).re = α.im by simp [Complex.mul_re],
      show Complex.I * ((y : ℂ) ^ 2 - 2 * (R : ℂ) * (y : ℂ)) =
        ((y ^ 2 - 2 * R * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hf_int_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := by
    intro a b ha hab
    have hreal : IntervalIntegrable (fun y : ℝ ↦ y ^ α.im) volume a b :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine hreal.mono_fun' ?_ ?_
    · rw [uIoc_of_le hab]
      refine ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) measurableSet_Ioc
      have hy_pos : 0 < y := lt_of_le_of_lt ha hy.1
      exact ((Complex.continuousAt_ofReal_cpow_const y _ (Or.inr hy_pos.ne')).mul
        (by fun_prop)).continuousWithinAt
    · rw [uIoc_of_le hab]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [hf_norm (lt_of_le_of_lt ha hy.1)]
  have hsplit : ∫ y in (0 : ℝ)..R, f y =
      (∫ y in (0 : ℝ)..1, f y) + (∫ y in (1 : ℝ)..(R - 1), f y) +
        (∫ y in (R - 1)..R, f y) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int_sub le_rfl (by norm_num : (0 : ℝ) ≤ 1))
      (hf_int_sub (by norm_num) (by linarith : (1 : ℝ) ≤ R - 1))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int_sub le_rfl (by linarith : (0 : ℝ) ≤ R - 1))
      (hf_int_sub (by linarith) (by linarith : R - 1 ≤ R))
    rw [← h1] at h2; exact h2.symm
  have hb1 : ‖∫ y in (0 : ℝ)..1, f y‖ ≤ 2 := by
    have hle := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1)
      (f := f) (μ := volume) (by norm_num)
    refine hle.trans ?_
    have hmono : ∫ y in (0 : ℝ)..1, ‖f y‖ ≤ ∫ y in (0 : ℝ)..1, y ^ (-1 / 2 : ℝ) := by
      refine intervalIntegral.integral_mono_ae_restrict (by norm_num)
        (hf_int_sub le_rfl (by norm_num)).norm
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num)) ?_
      have hne0 : ∀ᵐ y : ℝ ∂volume.restrict (Icc 0 1), y ≠ 0 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with y hy hy0
      have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      rw [hf_norm hy_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hy_pos hy.2 (by linarith)
    refine hmono.trans_eq ?_
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
  have hb3 : ‖∫ y in (R - 1)..R, f y‖ ≤ R ^ (1 / 4 : ℝ) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := R - 1) (b := R) (f := f)
      (C := R ^ (1 / 4 : ℝ)) (fun y hy ↦ by
        rw [uIoc_of_le (by linarith)] at hy
        have hy_pos : 0 < y := by linarith [hy.1]
        have hy1 : 1 ≤ y := by linarith [hy.1]
        rw [hf_norm hy_pos]
        exact (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith : α.im ≤ 1 / 4)).trans
          (Real.rpow_le_rpow hy_pos.le hy.2 (by norm_num)))
    simpa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ R - (R - 1))] using hle
  have hb2 : ‖∫ y in (1 : ℝ)..(R - 1), f y‖ ≤ 7 * R ^ (1 / 4 : ℝ) := by
    let g : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (-Complex.I * α) / (2 * Complex.I * ((y : ℂ) - (R : ℂ)))
    let e : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((y : ℂ) ^ 2 - 2 * (R : ℂ) * (y : ℂ)))
    let g' : ℝ → ℂ := fun y ↦
      ((-Complex.I * α) * (y : ℂ) ^ (-1 - Complex.I * α) * (2 * Complex.I * ((y : ℂ) - (R : ℂ))) -
        (y : ℂ) ^ (-Complex.I * α) * (2 * Complex.I)) /
        (2 * Complex.I * ((y : ℂ) - (R : ℂ))) ^ 2
    have hderiv_ge : ∀ y ∈ uIcc (1 : ℝ) (R - 1),
        HasDerivAt (fun t ↦ g t * e t) (g' y * e y + f y) y := by
      intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      have hy_pos : 0 < y := by linarith [hy.1]
      have hyR_ne : (y : ℂ) - (R : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith [hy.2]
      have hden_ne : 2 * Complex.I * ((y : ℂ) - (R : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hyR_ne
      have hg_d : HasDerivAt g (g' y) y := by
        have hnum : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-Complex.I * α))
            ((-Complex.I * α) * (y : ℂ) ^ (-1 - Complex.I * α)) y := by
          have h := ((hasDerivAt_id (y : ℂ)).cpow_const (c := -Complex.I * α)
            (Or.inl (by simpa using hy_pos))).comp_ofReal
          exact h.congr_deriv (by
            simp only [id_eq, mul_one, show -Complex.I * α - 1 = -1 - Complex.I * α by ring])
        have hden : HasDerivAt (fun t : ℝ ↦ 2 * Complex.I * ((t : ℂ) - (R : ℂ)))
            (2 * Complex.I) y := by
          have h := (Complex.ofRealCLM.hasDerivAt (x := y)).sub_const (R : ℂ)
          simpa using h.const_mul (2 * Complex.I)
        exact hnum.div hden hden_ne
      have he_d : HasDerivAt e (2 * Complex.I * ((y : ℂ) - (R : ℂ)) * e y) y := by
        have hpoly : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t : ℂ) ^ 2 - 2 * (R : ℂ) * (t : ℂ)))
            (2 * Complex.I * ((y : ℂ) - (R : ℂ))) y := by
          have hx : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
          exact (((hx.fun_pow 2).sub (hx.const_mul (2 * (R : ℂ)))).const_mul Complex.I).congr_deriv
            (by ring)
        exact ((Complex.hasDerivAt_exp _).comp y hpoly).congr_deriv (by ring)
      refine (hg_d.fun_mul he_d).congr_deriv ?_
      dsimp only [f, g, e]
      field_simp [hden_ne]
    have hg'e_cont : ContinuousOn (fun y : ℝ ↦ g' y * e y) (uIcc 1 (R - 1)) := by
      intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      have hy_pos : 0 < y := by linarith [hy.1]
      have hden_ne : (2 * Complex.I * ((y : ℂ) - (R : ℂ))) ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_)
        intro h; have := congrArg Complex.re h; simp at this; linarith [hy.2]
      have hc1 := Complex.continuousAt_ofReal_cpow_const y (-1 - Complex.I * α) (Or.inr hy_pos.ne')
      have hc0 := Complex.continuousAt_ofReal_cpow_const y (-Complex.I * α) (Or.inr hy_pos.ne')
      dsimp only [g', e]
      exact ((((continuousAt_const.mul hc1).mul (by fun_prop)).sub
        (hc0.mul continuousAt_const)).div (by fun_prop) hden_ne |>.mul
          (by fun_prop)).continuousWithinAt
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ge
      ((hg'e_cont.intervalIntegrable).add (hf_int_sub (by norm_num) (by linarith)))
    rw [intervalIntegral.integral_add hg'e_cont.intervalIntegrable
      (hf_int_sub (by norm_num) (by linarith))] at hFTC
    have hrew : ∫ y in (1 : ℝ)..(R - 1), f y =
        (g (R - 1) * e (R - 1) - g 1 * e 1) - ∫ y in (1 : ℝ)..(R - 1), g' y * e y := by
      linear_combination hFTC
    rw [hrew]
    have he_norm : ∀ y : ℝ, ‖e y‖ = 1 := fun y ↦ by
      dsimp only [e]
      rw [show Complex.I * ((y : ℂ) ^ 2 - 2 * (R : ℂ) * (y : ℂ)) =
        ((y ^ 2 - 2 * R * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hg_bound : ∀ y : ℝ, 1 ≤ y → y ≤ R - 1 → ‖g y‖ ≤ y ^ α.im / (2 * (R - y)) :=
      fun y hy1 hyR ↦ by
        dsimp only [g]
        have hy_pos : 0 < y := by linarith
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos,
          show (-Complex.I * α).re = α.im by simp [Complex.mul_re],
          norm_mul, norm_mul, norm_ofNat, Complex.norm_I, mul_one,
          show (y : ℂ) - (R : ℂ) = ((y - R : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
    have hb_top : ‖g (R - 1) * e (R - 1)‖ ≤ R ^ (1 / 4 : ℝ) := by
      rw [norm_mul, he_norm, mul_one]
      have h1 := hg_bound (R - 1) (by linarith) le_rfl
      have h2 : (R - 1) ^ α.im ≤ R ^ (1 / 4 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ R - 1)
          (by linarith : α.im ≤ 1 / 4)).trans
          (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
      have h3 : 2 * (R - (R - 1)) = 2 := by ring
      rw [h3] at h1
      linarith [Real.rpow_nonneg hR_pos.le (1 / 4 : ℝ)]
    have hb_bot : ‖g 1 * e 1‖ ≤ 1 := by
      rw [norm_mul, he_norm, mul_one]
      have h1 := hg_bound 1 le_rfl (by linarith)
      rw [Real.one_rpow] at h1
      exact h1.trans ((div_le_one (by linarith)).mpr (by linarith))
    have hg'_int_bound : ‖∫ y in (1 : ℝ)..(R - 1), g' y * e y‖ ≤ 4 * R ^ (1 / 4 : ℝ) := by
      have hnorm_g' : ∀ y ∈ Icc (1 : ℝ) (R - 1),
          ‖g' y * e y‖ ≤ R ^ (1 / 4 : ℝ) * (y ^ (-2 : ℝ) + (R - y) ^ (-2 : ℝ)) := by
        intro y hy
        have hy_pos : 0 < y := by linarith [hy.1]
        have hRy_pos : 0 < R - y := by linarith [hy.2]
        have hden_norm : ‖(2 * Complex.I * ((y : ℂ) - (R : ℂ))) ^ 2‖ = 4 * (R - y) ^ 2 := by
          rw [norm_pow, norm_mul, norm_mul, norm_ofNat, Complex.norm_I, mul_one,
            show (y : ℂ) - (R : ℂ) = ((y - R : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
          ring
        rw [norm_mul, he_norm, mul_one]
        dsimp only [g']
        rw [norm_div, hden_norm]
        have hnum_le : ‖(-Complex.I * α) * (y : ℂ) ^ (-1 - Complex.I * α) *
              (2 * Complex.I * ((y : ℂ) - (R : ℂ))) -
            (y : ℂ) ^ (-Complex.I * α) * (2 * Complex.I)‖ ≤
            (1 / 4) * y ^ (α.im - 1) * (R - y) + 2 * y ^ α.im := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_mul, show ‖-Complex.I * α‖ = ‖α‖ by simp,
              Complex.norm_cpow_eq_rpow_re_of_pos hy_pos,
              show (-1 - Complex.I * α).re = α.im - 1 by simp [Complex.mul_re]; ring,
              norm_mul, norm_mul, norm_ofNat, Complex.norm_I, mul_one,
              show (y : ℂ) - (R : ℂ) = ((y - R : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
            have hnn : 0 ≤ y ^ (α.im - 1) * (2 * (R - y)) := by positivity
            nlinarith [hα]
          · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos,
              show (-Complex.I * α).re = α.im by simp [Complex.mul_re],
              norm_mul, norm_ofNat, Complex.norm_I, mul_one]
            linarith
        have hy_p : y ^ α.im ≤ R ^ (1 / 4 : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hy.1 (by linarith : α.im ≤ 1 / 4)).trans
            (Real.rpow_le_rpow hy_pos.le (by linarith [hy.2]) (by norm_num))
        have hy_amgm : 1 / (y * (R - y)) ≤ y ^ (-2 : ℝ) + (R - y) ^ (-2 : ℝ) := by
          have h1 : y ^ (-2 : ℝ) = (1 / y) ^ 2 := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy_pos.le,
              Real.rpow_natCast, one_div, inv_pow]
          have h2 : (R - y) ^ (-2 : ℝ) = (1 / (R - y)) ^ 2 := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hRy_pos.le,
              Real.rpow_natCast, one_div, inv_pow]
          rw [h1, h2, show 1 / (y * (R - y)) = (1 / y) * (1 / (R - y)) by
            field_simp [hy_pos.ne', hRy_pos.ne']]
          nlinarith [sq_nonneg (1 / y - 1 / (R - y))]
        have hterm1 : (1 / 4) * y ^ (α.im - 1) * (R - y) / (4 * (R - y) ^ 2) ≤
            (1 / 16) * (R ^ (1 / 4 : ℝ) * (y ^ (-2 : ℝ) + (R - y) ^ (-2 : ℝ))) := by
          have hsimp : (1 / 4) * y ^ (α.im - 1) * (R - y) / (4 * (R - y) ^ 2) =
              (1 / 16) * (y ^ α.im * (1 / (y * (R - y)))) := by
            rw [Real.rpow_sub hy_pos, Real.rpow_one]; field_simp [hy_pos.ne', hRy_pos.ne']; ring
          rw [hsimp]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hy_p hy_amgm (by positivity) (Real.rpow_nonneg hR_pos.le _)) (by norm_num)
        have hterm2 : 2 * y ^ α.im / (4 * (R - y) ^ 2) ≤
            (1 / 2) * (R ^ (1 / 4 : ℝ) * (y ^ (-2 : ℝ) + (R - y) ^ (-2 : ℝ))) := by
          have hsimp : 2 * y ^ α.im / (4 * (R - y) ^ 2) =
              (1 / 2) * (y ^ α.im * (R - y) ^ (-2 : ℝ)) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hRy_pos.le,
              Real.rpow_natCast]
            field_simp [hRy_pos.ne']; ring
          rw [hsimp]
          have hy2_nn : 0 ≤ y ^ (-2 : ℝ) := Real.rpow_nonneg hy_pos.le _
          exact mul_le_mul_of_nonneg_left (mul_le_mul hy_p (by linarith)
            (Real.rpow_nonneg hRy_pos.le _) (Real.rpow_nonneg hR_pos.le _)) (by norm_num)
        refine (div_le_div_of_nonneg_right hnum_le (by positivity)).trans ?_
        rw [add_div]
        have hnn : 0 ≤ R ^ (1 / 4 : ℝ) * (y ^ (-2 : ℝ) + (R - y) ^ (-2 : ℝ)) := by
          have : 0 ≤ y ^ (-2 : ℝ) := Real.rpow_nonneg hy_pos.le _
          have : 0 ≤ (R - y) ^ (-2 : ℝ) := Real.rpow_nonneg hRy_pos.le _
          have : 0 ≤ R ^ (1 / 4 : ℝ) := Real.rpow_nonneg hR_pos.le _
          positivity
        linarith
      have hint_y : IntervalIntegrable (fun y : ℝ ↦ y ^ (-2 : ℝ)) volume 1 (R - 1) := by
        refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
        rw [uIcc_of_le (by linarith)] at hy
        exact (Real.continuousAt_rpow_const y _ (Or.inl (by linarith [hy.1]))).continuousWithinAt
      have hint_Ry : IntervalIntegrable (fun y : ℝ ↦ (R - y) ^ (-2 : ℝ)) volume 1 (R - 1) := by
        refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
        rw [uIcc_of_le (by linarith)] at hy
        have hc : ContinuousAt (fun t : ℝ ↦ R - t) y := by fun_prop
        exact ((Real.continuousAt_rpow_const (R - y) (-2 : ℝ)
          (Or.inl (by linarith [hy.2]))).comp (x := y) hc).continuousWithinAt
      have hint_rhs : IntervalIntegrable
          (fun y : ℝ ↦ R ^ (1 / 4 : ℝ) * (y ^ (-2 : ℝ) + (R - y) ^ (-2 : ℝ))) volume 1 (R - 1) :=
        (hint_y.add hint_Ry).const_mul _
      have hle := (intervalIntegral.norm_integral_le_integral_norm (a := (1 : ℝ)) (b := R - 1)
        (by linarith)).trans (intervalIntegral.integral_mono_ae_restrict (by linarith)
          hg'e_cont.intervalIntegrable.norm hint_rhs (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            exact hnorm_g' y hy))
      refine hle.trans ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_y hint_Ry]
      have hiy : ∫ y in (1 : ℝ)..(R - 1), y ^ (-2 : ℝ) ≤ 1 := by
        rw [integral_rpow (Or.inr ⟨by norm_num, by
          intro h0; rw [uIcc_of_le (by linarith)] at h0; linarith [h0.1]⟩)]
        have h1 : ((R - 1) ^ (-2 + 1 : ℝ) - (1 : ℝ) ^ (-2 + 1 : ℝ)) / (-2 + 1) =
            1 - (R - 1) ^ (-1 : ℝ) := by norm_num; ring
        rw [h1]
        linarith [Real.rpow_nonneg (by linarith : 0 ≤ R - 1) (-1 : ℝ)]
      have hiRy : ∫ y in (1 : ℝ)..(R - 1), (R - y) ^ (-2 : ℝ) ≤ 1 := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (f := fun t : ℝ ↦ t ^ (-2 : ℝ)) R (a := 1) (b := R - 1)
        rw [show R - (R - 1) = 1 by ring] at hcomp
        rw [hcomp]
        exact hiy
      have hR_nn : 0 ≤ R ^ (1 / 4 : ℝ) := Real.rpow_nonneg hR_pos.le _
      nlinarith
    have hR1 : 1 ≤ R ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    calc
      ‖(g (R - 1) * e (R - 1) - g 1 * e 1) - ∫ y in (1 : ℝ)..(R - 1), g' y * e y‖
          ≤ ‖g (R - 1) * e (R - 1) - g 1 * e 1‖ + ‖∫ y in (1 : ℝ)..(R - 1), g' y * e y‖ :=
            norm_sub_le _ _
      _ ≤ (‖g (R - 1) * e (R - 1)‖ + ‖g 1 * e 1‖) + ‖∫ y in (1 : ℝ)..(R - 1), g' y * e y‖ := by
            linarith [norm_sub_le (g (R - 1) * e (R - 1)) (g 1 * e 1)]
      _ ≤ (R ^ (1 / 4 : ℝ) + 1) + 4 * R ^ (1 / 4 : ℝ) := by linarith
      _ ≤ 7 * R ^ (1 / 4 : ℝ) := by linarith
  have hR1 : 1 ≤ R ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  rw [hsplit]
  calc
    ‖(∫ y in (0 : ℝ)..1, f y) + (∫ y in (1 : ℝ)..(R - 1), f y) + (∫ y in (R - 1)..R, f y)‖
        ≤ ‖(∫ y in (0 : ℝ)..1, f y) + (∫ y in (1 : ℝ)..(R - 1), f y)‖ +
          ‖∫ y in (R - 1)..R, f y‖ := norm_add_le _ _
    _ ≤ ‖∫ y in (0 : ℝ)..1, f y‖ + ‖∫ y in (1 : ℝ)..(R - 1), f y‖ +
          ‖∫ y in (R - 1)..R, f y‖ := by
          linarith [norm_add_le (∫ y in (0 : ℝ)..1, f y) (∫ y in (1 : ℝ)..(R - 1), f y)]
    _ ≤ 2 + 7 * R ^ (1 / 4 : ℝ) + R ^ (1 / 4 : ℝ) := by linarith
    _ ≤ 12 * R ^ (1 / 4 : ℝ) := by linarith

/-- Uniform polynomial growth bound `‖weberH 1 α R‖ ≤ 40 * exp (π / 8) * R ^ (1 / 4)` for
`‖α‖ ≤ 1 / 8` and `R ≥ 4`. -/
theorem norm_weberH_pos_le {α : ℂ} (hα : ‖α‖ ≤ 1 / 8) {R : ℝ} (hR : 4 ≤ R) :
    ‖weberH 1 α R‖ ≤ 40 * Real.exp (Real.pi / 8) * R ^ (1 / 4 : ℝ) := by
  have hα_im : |α.im| < 1 / 2 := lt_of_le_of_lt ((Complex.abs_im_le_norm α).trans hα) (by norm_num)
  have hα_hi : α.im ≤ 1 / 8 := (abs_le.mp ((Complex.abs_im_le_norm α).trans hα)).2
  have hR_pos : 0 < R := by linarith
  rw [weberH_pos_eq_shift hα_im hR_pos]
  have htail : ‖Complex.exp (-Complex.I * (R : ℂ) ^ 2) *
      (∫ x : ℝ in Ioi 0, ((1 - Complex.I) * (R : ℂ) + (x : ℂ)) ^ (-Complex.I * α) *
        Complex.exp (-((x : ℂ) ^ 2 / 2)))‖ ≤
      6 * Real.exp (Real.pi / 16) * R ^ (1 / 4 : ℝ) := by
    rw [norm_mul, show -Complex.I * (R : ℂ) ^ 2 = ((-(R ^ 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    set E : ℝ := Real.exp (Real.pi / 16)
    have h0_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) (Ioi 0) volume :=
      (integrableOn_rpow_exp_neg_half_sq_Ioi (p := 0) (by norm_num) 0).congr_fun
        (fun x _ ↦ by simp) measurableSet_Ioi
    have h1_int : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-(x ^ 2 / 2))) (Ioi 0) volume :=
      (integrableOn_rpow_exp_neg_half_sq_Ioi (p := 1) (by norm_num) 0).congr_fun
        (fun x _ ↦ by simp) measurableSet_Ioi
    have hdom_int : IntegrableOn (fun x : ℝ ↦
        E * (2 * R ^ (1 / 4 : ℝ) * Real.exp (-(x ^ 2 / 2)) +
          2 * (x * Real.exp (-(x ^ 2 / 2))))) (Ioi 0) volume :=
      ((h0_int.const_mul _).add (h1_int.const_mul _)).const_mul E
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦
        ((1 - Complex.I) * (R : ℂ) + (x : ℂ)) ^ (-Complex.I * α) *
          Complex.exp (-((x : ℂ) ^ 2 / 2))) (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioi
      have hzre : 0 < ((1 - Complex.I) * (R : ℂ) + (x : ℂ)).re := by
        simp [Complex.mul_re]; linarith [mem_Ioi.mp hx]
      have hc : ContinuousAt (fun t : ℝ ↦ (1 - Complex.I) * (R : ℂ) + (t : ℂ)) x := by fun_prop
      have hexp : ContinuousAt (fun t : ℝ ↦ Complex.exp (-((t : ℂ) ^ 2 / 2))) x := by fun_prop
      exact (((continuousAt_cpow_const_pos_re (c := -Complex.I * α) hzre).comp (x := x) hc).mul
        hexp).continuousWithinAt
    have hpt : ∀ x ∈ Ioi (0 : ℝ),
        ‖((1 - Complex.I) * (R : ℂ) + (x : ℂ)) ^ (-Complex.I * α) *
          Complex.exp (-((x : ℂ) ^ 2 / 2))‖ ≤
        E * (2 * R ^ (1 / 4 : ℝ) * Real.exp (-(x ^ 2 / 2)) +
          2 * (x * Real.exp (-(x ^ 2 / 2)))) := by
      intro x hx
      rw [mem_Ioi] at hx
      set z : ℂ := (1 - Complex.I) * (R : ℂ) + (x : ℂ)
      have hzre : 0 < z.re := by simp [z, Complex.mul_re]; linarith
      have hnb := norm_one_sub_I_mul_add_bounds R x hR_pos.le hx.le
      have h1_le_z : 1 ≤ ‖z‖ := le_trans (by linarith) hnb.2.1
      have hz_pow : ‖z‖ ^ α.im ≤ 2 * R ^ (1 / 4 : ℝ) + 2 * x := by
        have h1 : ‖z‖ ^ α.im ≤ ‖z‖ ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1_le_z (by linarith)
        have h2 : ‖z‖ ^ (1 / 4 : ℝ) ≤ (2 * (R + x)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hnb.2.2 (by norm_num)
        have hR_nn : 0 ≤ R ^ (1 / 4 : ℝ) := Real.rpow_nonneg hR_pos.le _
        have h3 : (2 * (R + x)) ^ (1 / 4 : ℝ) ≤ 2 * R ^ (1 / 4 : ℝ) + 2 * x := by
          by_cases hxR : x ≤ R
          · have h5 := Real.rpow_le_rpow (by linarith : 0 ≤ 2 * (R + x))
              (by linarith : 2 * (R + x) ≤ 4 * R) (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [Real.mul_rpow (by norm_num) hR_pos.le] at h5
            have h4p : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
              have hsq : ((4 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                norm_num
              nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (1 / 4 : ℝ)]
            nlinarith
          · push Not at hxR
            have h5 := Real.rpow_le_rpow (by linarith : 0 ≤ 2 * (R + x))
              (by linarith : 2 * (R + x) ≤ 4 * x) (by norm_num : (0 : ℝ) ≤ 1 / 4)
            have h6 : (4 * x) ^ (1 / 4 : ℝ) ≤ (4 * x) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            have h7 : (4 * x) ^ (1 / 2 : ℝ) ≤ 2 * x := by
              rw [← Real.sqrt_eq_rpow]
              have := Real.sq_sqrt (by linarith : 0 ≤ 4 * x)
              nlinarith [Real.sqrt_nonneg (4 * x)]
            linarith
        linarith
      have hexp_re : (-((x : ℂ) ^ 2 / 2)).re = -(x ^ 2 / 2) := by
        rw [show -((x : ℂ) ^ 2 / 2) = ((-(x ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
      rw [norm_mul, Complex.norm_exp, hexp_re]
      have hcp : ‖z ^ (-Complex.I * α)‖ ≤ ‖z‖ ^ α.im * E :=
        (norm_cpow_neg_I_mul_le hzre).trans
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos] : Real.pi / 2 * ‖α‖ ≤ Real.pi / 16))
            (Real.rpow_nonneg (norm_nonneg z) _))
      have hstep : ‖z ^ (-Complex.I * α)‖ ≤ E * (2 * R ^ (1 / 4 : ℝ) + 2 * x) := by
        refine hcp.trans ?_
        rw [mul_comm _ E]
        exact mul_le_mul_of_nonneg_left hz_pow (Real.exp_pos _).le
      exact (mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le).trans_eq (by ring)
    have hint : IntegrableOn (fun x : ℝ ↦
        ((1 - Complex.I) * (R : ℂ) + (x : ℂ)) ^ (-Complex.I * α) *
          Complex.exp (-((x : ℂ) ^ 2 / 2))) (Ioi 0) volume :=
      hdom_int.mono' hmeas (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact hpt x hx)
    have hle := (norm_integral_le_integral_norm _).trans (integral_mono_ae hint.norm hdom_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hpt x hx))
    refine hle.trans ?_
    have h0_val : ∫ x : ℝ in Ioi 0, Real.exp (-(x ^ 2 / 2)) ≤ 2 := by
      have h := integral_gaussian_Ioi (1 / 2 : ℝ)
      have hrew : ∫ x : ℝ in Ioi 0, Real.exp (-(x ^ 2 / 2)) =
          ∫ x : ℝ in Ioi 0, Real.exp (-(1 / 2) * x ^ 2) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by congr 1; ring
      rw [hrew, h]
      have hsqrt : Real.sqrt (Real.pi / (1 / 2)) ≤ 4 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
      linarith
    have h1_val : ∫ x : ℝ in Ioi 0, x * Real.exp (-(x ^ 2 / 2)) = 1 := by
      have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto
        (f := fun x : ℝ ↦ -Real.exp (-(x ^ 2 / 2)))
        (f' := fun x : ℝ ↦ x * Real.exp (-(x ^ 2 / 2)))
        (a := 0) (m := 0)
        (by fun_prop)
        (fun x _ ↦ by
          have hp : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x :=
            ((((hasDerivAt_id x).fun_pow 2).div_const 2).neg).congr_deriv (by simp)
          exact ((Real.hasDerivAt_exp _).comp x hp).neg.congr_deriv (by ring))
        h1_int
        (by
          have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
            refine squeeze_zero (fun x ↦ (Real.exp_pos _).le)
              (fun x ↦ Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 1)] :
                -(x ^ 2 / 2) ≤ 1 / 2 - x)) ?_
            have ht : Tendsto (fun x : ℝ ↦ 1 / 2 - x) atTop atBot := by
              simpa [sub_eq_add_neg] using
                tendsto_atBot_add_const_left atTop (1 / 2 : ℝ) tendsto_neg_atTop_atBot
            exact Real.tendsto_exp_atBot.comp ht
          simpa using h0.neg)
      simpa using hFTC
    rw [integral_const_mul, integral_add (h0_int.const_mul _) (h1_int.const_mul _),
      integral_const_mul, integral_const_mul, h1_val]
    have hR1 : 1 ≤ R ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hE_pos : 0 < E := Real.exp_pos _
    have hinner : 2 * R ^ (1 / 4 : ℝ) * (∫ x : ℝ in Ioi 0, Real.exp (-(x ^ 2 / 2))) + 2 * 1 ≤
        6 * R ^ (1 / 4 : ℝ) := by nlinarith
    nlinarith
  have hpref : ‖(1 - Complex.I : ℂ) ^ (1 - Complex.I * α)‖ ≤ 2 * Real.exp (Real.pi / 8) := by
    have h1m : (1 - Complex.I : ℂ) ^ (1 - Complex.I * α) =
        (1 - Complex.I) * (1 - Complex.I) ^ (-Complex.I * α) := by
      rw [show (1 : ℂ) - Complex.I * α = 1 + (-Complex.I * α) by ring,
        Complex.cpow_add _ _ (by intro h; have := congrArg Complex.re h; norm_num at this),
        Complex.cpow_one]
    rw [h1m, norm_mul]
    have hnorm1m_sq : ‖(1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    have h1m_ge : 1 ≤ ‖(1 - Complex.I : ℂ)‖ := by nlinarith [norm_nonneg (1 - Complex.I : ℂ)]
    have hcp := norm_cpow_neg_I_mul_le (z := 1 - Complex.I) (α := α) (by norm_num)
    have hpow_le : ‖(1 - Complex.I : ℂ)‖ ^ α.im ≤ ‖(1 - Complex.I : ℂ)‖ ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1m_ge (by linarith)
    have hmul_pow : ‖(1 - Complex.I : ℂ)‖ * ‖(1 - Complex.I : ℂ)‖ ^ (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (‖(1 - Complex.I : ℂ)‖ * ‖(1 - Complex.I : ℂ)‖ ^ (1 / 2 : ℝ)) ^ 2 ≤ 4 := by
        rw [mul_pow, hnorm1m_sq, ← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg _)]
        nlinarith [norm_one_sub_I_le_two]
      have hrp_nn : 0 ≤ ‖(1 - Complex.I : ℂ)‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      nlinarith [norm_nonneg (1 - Complex.I : ℂ)]
    have hexp_le : Real.exp (Real.pi / 2 * ‖α‖) ≤ Real.exp (Real.pi / 8) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc
      ‖(1 - Complex.I : ℂ)‖ * ‖(1 - Complex.I : ℂ) ^ (-Complex.I * α)‖
          ≤ ‖(1 - Complex.I : ℂ)‖ * (‖(1 - Complex.I : ℂ)‖ ^ α.im *
              Real.exp (Real.pi / 2 * ‖α‖)) :=
            mul_le_mul_of_nonneg_left hcp (norm_nonneg _)
      _ ≤ ‖(1 - Complex.I : ℂ)‖ * (‖(1 - Complex.I : ℂ)‖ ^ (1 / 2 : ℝ) *
              Real.exp (Real.pi / 8)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpow_le hexp_le (Real.exp_pos _).le
              (Real.rpow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
      _ = (‖(1 - Complex.I : ℂ)‖ * ‖(1 - Complex.I : ℂ)‖ ^ (1 / 2 : ℝ)) *
            Real.exp (Real.pi / 8) := by ring
      _ ≤ 2 * Real.exp (Real.pi / 8) := mul_le_mul_of_nonneg_right hmul_pow (Real.exp_pos _).le
  have hosc := norm_oscillatory_integral_le hα hR
  have hexp_mono : Real.exp (Real.pi / 16) ≤ Real.exp (Real.pi / 8) :=
    Real.exp_le_exp.mpr (by linarith [Real.pi_pos])
  have hR_nn : 0 ≤ R ^ (1 / 4 : ℝ) := Real.rpow_nonneg hR_pos.le _
  have hE_nn : 0 ≤ Real.exp (Real.pi / 8) := (Real.exp_pos _).le
  refine (norm_add_le _ _).trans ?_
  have hm : ‖(1 - Complex.I : ℂ) ^ (1 - Complex.I * α) *
        ∫ y in (0 : ℝ)..R, (y : ℂ) ^ (-Complex.I * α) *
          Complex.exp (Complex.I * ((y : ℂ) ^ 2 - 2 * (R : ℂ) * (y : ℂ)))‖ ≤
      2 * Real.exp (Real.pi / 8) * (12 * R ^ (1 / 4 : ℝ)) := by
    rw [norm_mul]
    exact mul_le_mul hpref hosc (norm_nonneg _) (by positivity)
  nlinarith

end Complex
