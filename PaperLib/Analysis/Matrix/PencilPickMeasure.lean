module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import PaperLib.Analysis.Matrix.ResolventContour
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Complex.Pick.Boundary
import TauCeti.Analysis.Complex.Pick.Nevanlinna
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Pick-Function Positivity for Hermitian Matrix Pencil Resolvent Contour Integrals

For Hermitian matrices `X, Y : Matrix ι ι ℂ` with `IsUnit X.det`, the sum of the upper-half-plane
roots of the matrix pencil `w ↦ (w • 1 - Y) * X⁻¹` is a Pick function whose Nevanlinna representing
measure is compactly supported on `ℝ`. Matching the power series at infinity with the Neumann
expansion of the resolvent contour integral yields nonnegativity of the even contour moments
`Re ((2πi)⁻¹ ∮ z^(2k - 2) tr(((z • 1 - X)⁻¹ * Y)^(2k)) dz)`.

## Main results

* `PaperLib.Matrix.re_circleIntegral_resolvent_pow_nonneg`: nonnegativity of the real part of the
  normalized resolvent contour integral `(2πi)⁻¹ ∮ z^(2k - 2) tr(((z • 1 - X)⁻¹ * Y)^(2k)) dz`.

## References

* O. Heinävaara, *Tracial joint spectral measures*, *Invent. Math.* 239(2) (2025), 505–526,
  DOI:10.1007/s00222-024-01311-0.
-/

public section

noncomputable section

open scoped Matrix ComplexConjugate Real
open Complex Filter Matrix MeasureTheory Metric PaperLib Polynomial Set Topology

namespace PaperLib.Matrix

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma continuous_deriv_circleMap (c : ℂ) (r : ℝ) :
    Continuous (deriv (circleMap c r)) := by
  have h : deriv (circleMap c r) = fun θ : ℝ ↦ circleMap 0 r θ * Complex.I := by
    ext θ; exact deriv_circleMap c r θ
  rw [h]
  exact (continuous_circleMap 0 r).mul continuous_const

open scoped Matrix.Norms.L2Operator in
private lemma norm_le_l2_opNorm_of_mem_charpoly_roots (A : Matrix ι ι ℂ) {η : ℂ}
    (hη : η ∈ A.charpoly.roots) : ‖η‖ ≤ ‖A‖ := by
  have hdet : (η • (1 : Matrix ι ι ℂ) - A).det = 0 := by
    rw [← charpoly_eval_eq_det_smul_sub]
    exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hη
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : A *ᵥ v = η • v := by
    have h1 : (η • (1 : Matrix ι ι ℂ)) *ᵥ v - A *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hv_eq
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using (sub_eq_zero.mp h1).symm
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun hx0 ↦ hv_ne (funext fun i ↦ by
    simpa [x] using congrArg (fun y : EuclideanSpace ℂ ι ↦ y i) hx0)
  let L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  have hAx : L x = η • x := by
    ext i
    simpa [L, x, Matrix.toEuclideanLin] using congrArg (fun w : ι → ℂ ↦ w i) hAv
  have hle := ContinuousLinearMap.le_opNorm L x
  rw [hAx, norm_smul, show ‖L‖ = ‖A‖ from (Matrix.l2_opNorm_def A).symm] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hx_ne)

/-! ### Part 3: Scalar power series helpers and circle inversion -/

private lemma hasFPowerSeriesOnBall_of_hasSum_ball
    {h : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ z ^ n * c n) (h z)) :
    HasFPowerSeriesOnBall h (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal R) := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hr_le : ENNReal.ofReal R ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr_lt ↦ ?_
    induction r with
    | top => exact absurd hr_lt (not_lt_of_ge le_top)
    | coe r =>
      have hrR : (r : ℝ) < R := by
        simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofReal hR.le] using
          ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hr_lt
      have hsum := hh ((r : ℝ) : ℂ) (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]; exact hrR)
      have hnorm0 : Tendsto (fun n : ℕ ↦ ‖((r : ℝ) : ℂ) ^ n * c n‖) atTop (𝓝 0) := by
        simpa using hsum.summable.tendsto_atTop_zero.norm
      refine p.le_radius_of_tendsto (hnorm0.congr fun n ↦ ?_)
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg r.coe_nonneg, mul_comm]
  refine ⟨hr_le, ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ ?_⟩
  rw [zero_add]
  refine (hh y (by
    simpa [Metric.mem_eball, Metric.mem_ball, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff hR] using hy)).congr_fun
    fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

private lemma analyticOnNhd_of_hasSum_ball
    {h : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ z ^ n * c n) (h z)) :
    AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) R) :=
  fun _ hz ↦ (hasFPowerSeriesOnBall_of_hasSum_ball hR hh).analyticAt_of_mem (by
    simpa [Metric.mem_eball, Metric.mem_ball, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff hR] using hz)

private lemma eq_coeff_of_hasSum_ball
    {h : ℂ → ℂ} {c d : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ z ^ n * c n) (h z))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ z ^ n * d n) (h z)) (n : ℕ) :
    c n = d n := by
  have h1 := (hasFPowerSeriesOnBall_of_hasSum_ball hR hc).factorial_smul 1 n
  have h2 := (hasFPowerSeriesOnBall_of_hasSum_ball hR hd).factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul] at h1 h2
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (h1.trans h2.symm)

private lemma circleIntegral_inv_eq_neg_circleIntegral
    {c₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hpos : 0 < c₀ - r₀)
    {g : ℂ → ℂ}
    (hg : ContinuousOn g
      (Metric.sphere ((((c₀ - r₀)⁻¹ + (c₀ + r₀)⁻¹) / 2 : ℝ) : ℂ)
        (((c₀ - r₀)⁻¹ - (c₀ + r₀)⁻¹) / 2))) :
    (∮ α in C(((((c₀ - r₀)⁻¹ + (c₀ + r₀)⁻¹) / 2 : ℝ) : ℂ),
        (((c₀ - r₀)⁻¹ - (c₀ + r₀)⁻¹) / 2)), g α) =
      -(∮ z in C((c₀ : ℂ), r₀), g z⁻¹ * (z⁻¹) ^ 2) := by
  set a : ℝ := c₀ - r₀; set b : ℝ := c₀ + r₀
  have ha : 0 < a := hpos
  have hb : 0 < b := by linarith
  have hc₀ : 0 < c₀ := by linarith
  set c₁ : ℝ := (a⁻¹ + b⁻¹) / 2; set r₁ : ℝ := (a⁻¹ - b⁻¹) / 2
  have hr₁ : 0 < r₁ := by have := inv_strictAnti₀ ha (by linarith : a < b); dsimp [r₁]; linarith
  set t : ℝ := r₀ / c₀
  have ht_pos : 0 < t := div_pos hr₀ hc₀
  have ht_lt : t < 1 := (div_lt_one hc₀).mpr (by linarith)
  have hdenom_ne : ∀ θ : ℝ, (1 : ℂ) + (t : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 := fun θ h0 ↦ by
    have hnorm : ‖(t : ℂ) * Complex.exp (Complex.I * θ)‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 : ‖(t : ℂ) * Complex.exp (Complex.I * θ)‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    linarith
  set u : ℝ → ℂ := fun θ ↦
    -(Complex.exp (Complex.I * θ) + (t : ℂ)) / ((1 : ℂ) + (t : ℂ) * Complex.exp (Complex.I * θ))
  set φ' : ℝ → ℝ := fun θ ↦
    (1 - t ^ 2) / ‖(1 : ℂ) + (t : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2
  have hφ'_cont : Continuous φ' :=
    continuous_const.div (((by fun_prop : Continuous fun θ : ℝ ↦
      (1 : ℂ) + (t : ℂ) * Complex.exp (Complex.I * θ)).norm).pow 2)
      (fun θ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hdenom_ne θ)))
  set φ : ℝ → ℝ := fun θ ↦ Real.pi + ∫ s in (0 : ℝ)..θ, φ' s
  have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ (φ' θ) θ := fun θ ↦
    (intervalIntegral.integral_hasDerivAt_right (hφ'_cont.intervalIntegrable 0 θ)
      (hφ'_cont.stronglyMeasurableAtFilter _ _) hφ'_cont.continuousAt).const_add Real.pi
  have hconj_exp : ∀ θ : ℝ, starRingEnd ℂ (Complex.exp (Complex.I * θ)) =
      (Complex.exp (Complex.I * θ))⁻¹ := fun θ ↦ by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, Complex.exp_neg]
  have hu_deriv : ∀ θ : ℝ, HasDerivAt u (Complex.I * (φ' θ : ℂ) * u θ) θ := fun θ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
      simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I).cexp
    have hnum : HasDerivAt (fun s : ℝ ↦ -(Complex.exp (Complex.I * (s : ℂ)) + (t : ℂ)))
        (-(Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) θ := (hexp.add_const (t : ℂ)).neg
    have hden : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + (t : ℂ) * Complex.exp (Complex.I * (s : ℂ)))
        ((t : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) θ :=
      (hexp.const_mul (t : ℂ)).const_add (1 : ℂ)
    convert hnum.div hden (hdenom_ne θ) using 1
    set w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hden_ne : (1 : ℂ) + (t : ℂ) * w ≠ 0 := hdenom_ne θ
    have hwt_ne : w + (t : ℂ) ≠ 0 := fun h0 ↦ by
      have h2 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
      rw [show ‖w‖ = 1 by dsimp [w]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I],
        norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at h2
      linarith
    have hconj_w : starRingEnd ℂ w = w⁻¹ := hconj_exp θ
    have hnorm_sq : ((‖(1 : ℂ) + (t : ℂ) * w‖ : ℂ) ^ 2) =
        ((1 : ℂ) + (t : ℂ) * w) * ((w + (t : ℂ)) / w) := by
      have hmc := Complex.mul_conj' ((1 : ℂ) + (t : ℂ) * w)
      simp only [map_add, map_one, map_mul, Complex.conj_ofReal, hconj_w] at hmc
      rw [← hmc]; field_simp [hw_ne]
    change Complex.I * (((1 - t ^ 2 : ℝ) / ‖(1 : ℂ) + (t : ℂ) * w‖ ^ 2 : ℝ) : ℂ) *
      (-(w + (t : ℂ)) / ((1 : ℂ) + (t : ℂ) * w)) = _
    push_cast; rw [hnorm_sq]; field_simp [hden_ne, hw_ne, hwt_ne]; ring
  have hu_eq_exp : ∀ θ : ℝ, u θ = Complex.exp (Complex.I * φ θ) := by
    set H : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * φ θ) * u θ
    have hH_deriv : ∀ θ : ℝ, HasDerivAt H 0 θ := fun θ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -Complex.I * (φ s : ℂ)) (-Complex.I * (φ' θ : ℂ)) θ := by
        simpa using ((hφ_deriv θ).ofReal_comp).const_mul (-Complex.I)
      convert h1.cexp.mul (hu_deriv θ) using 1; ring
    have hH0 : H 0 = 1 := by
      have ht1 : (1 : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + t ≠ 0)
      dsimp [H, u, φ]
      rw [intervalIntegral.integral_same, add_zero, neg_mul, Complex.exp_neg, mul_comm Complex.I,
        Complex.exp_pi_mul_I]
      simp only [mul_zero, Complex.exp_zero, mul_one, inv_neg, inv_one]; field_simp [ht1]
    intro θ
    have h1 := (is_const_of_deriv_eq_zero (fun s ↦ (hH_deriv s).differentiableAt)
      (fun s ↦ (hH_deriv s).deriv) θ 0).trans hH0
    calc u θ = Complex.exp (Complex.I * φ θ) * H θ := by
          dsimp [H]; rw [← mul_assoc, ← Complex.exp_add]; simp [neg_mul]
      _ = Complex.exp (Complex.I * φ θ) := by rw [h1, mul_one]
  have hφ_two_pi : φ (2 * Real.pi) = 3 * Real.pi := by
    set P : ℂ → ℂ := fun z ↦ (1 - (t : ℂ) * z) / (1 + (t : ℂ) * z)
    have hP_den : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (1 : ℂ) + (t : ℂ) * z ≠ 0 := fun z hz h0 ↦ by
      have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have h1 : ‖(t : ℂ) * z‖ ≤ t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact mul_le_of_le_one_right ht_pos.le hz1
      have h2 : ‖(t : ℂ) * z‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
      linarith
    have hP_diff : DifferentiableOn ℂ P (Metric.closedBall (0 : ℂ) 1) :=
      (differentiableOn_const 1 |>.sub (differentiableOn_const _ |>.mul differentiableOn_id)).div
        (differentiableOn_const 1 |>.add (differentiableOn_const _ |>.mul differentiableOn_id))
        hP_den
    have hcif := hP_diff.circleIntegral_sub_inv_smul (Metric.mem_ball_self zero_lt_one)
    rw [show P 0 = 1 by simp [P], smul_eq_mul, mul_one] at hcif
    have hci_eq : (∮ z in C((0 : ℂ), 1), (z - 0)⁻¹ • P z) =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), P (Complex.exp (Complex.I * (θ : ℂ))) := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [deriv_circleMap, circleMap, zero_add, Complex.ofReal_one, one_mul, sub_zero,
        smul_eq_mul, mul_comm Complex.I (θ : ℂ)]
      field_simp [Complex.exp_ne_zero _]
    have hint_P : (∫ θ in (0 : ℝ)..(2 * Real.pi), P (Complex.exp (Complex.I * (θ : ℂ)))) =
        (2 * Real.pi : ℂ) :=
      mul_left_cancel₀ Complex.I_ne_zero (by rw [← hci_eq, hcif]; ring)
    have hP_cont : Continuous (fun θ : ℝ ↦ P (Complex.exp (Complex.I * (θ : ℂ)))) :=
      (continuous_const.sub (continuous_const.mul (by fun_prop))).div
        (continuous_const.add (continuous_const.mul (by fun_prop))) hdenom_ne
    have hre_eq : ∀ θ : ℝ, (P (Complex.exp (Complex.I * (θ : ℂ)))).re = φ' θ := fun θ ↦ by
      set w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      have hconj_w : starRingEnd ℂ w = w⁻¹ := hconj_exp θ
      have hww : w * starRingEnd ℂ w = 1 := by rw [hconj_w, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
      have hnorm_sq : ((‖(1 : ℂ) + (t : ℂ) * w‖ ^ 2 : ℝ) : ℂ) =
          ((1 : ℂ) + (t : ℂ) * w) * ((1 : ℂ) + (t : ℂ) * starRingEnd ℂ w) := by
        have hmc := Complex.mul_conj' ((1 : ℂ) + (t : ℂ) * w)
        simp only [map_add, map_one, map_mul, Complex.conj_ofReal] at hmc
        exact_mod_cast hmc.symm
      have hconj_ne : (1 : ℂ) + (t : ℂ) * starRingEnd ℂ w ≠ 0 := fun h0 ↦ hdenom_ne θ (by
        simpa [map_add, map_mul, Complex.conj_ofReal] using congrArg (starRingEnd ℂ) h0)
      have hrew : P w = (((1 - t ^ 2 : ℝ) : ℂ) + (t : ℂ) * (starRingEnd ℂ w - w)) /
          ((‖(1 : ℂ) + (t : ℂ) * w‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [P]; rw [hnorm_sq, div_eq_div_iff (hdenom_ne θ) (mul_ne_zero (hdenom_ne θ) hconj_ne)]
        have hnum : (1 - (t : ℂ) * w) * (1 + (t : ℂ) * starRingEnd ℂ w) =
            ((1 - t ^ 2 : ℝ) : ℂ) + (t : ℂ) * (starRingEnd ℂ w - w) := by
          linear_combination -(t : ℂ) ^ 2 * hww + (by push_cast; ring : (1 : ℂ) - (t : ℂ) ^ 2 =
            ((1 - t ^ 2 : ℝ) : ℂ))
        rw [← hnum]; ring
      rw [hrew, Complex.div_ofReal_re]
      simp only [φ', w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.sub_re,
        Complex.conj_re, Complex.ofReal_im, sub_self, mul_zero, zero_mul, add_zero]
    have hint_φ' : (∫ θ in (0 : ℝ)..(2 * Real.pi), φ' θ) = 2 * Real.pi := by
      have h1 := congrArg Complex.re hint_P
      rw [← Complex.reCLM_apply,
        ← Complex.reCLM.intervalIntegral_comp_comm (hP_cont.intervalIntegrable _ _)] at h1
      simpa only [Complex.reCLM_apply, hre_eq, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using h1
    dsimp [φ]; rw [hint_φ']; ring
  have hz_ne : ∀ θ : ℝ, circleMap (c₀ : ℂ) r₀ θ ≠ 0 := fun θ h0 ↦ by
    have h2 := congrArg norm (eq_neg_of_add_eq_zero_right (by simpa [circleMap] using h0))
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg, Real.norm_of_nonneg hc₀.le] at h2
    linarith
  have hcircle_inv : ∀ θ : ℝ,
      circleMap (c₁ : ℂ) r₁ (φ θ) = (circleMap (c₀ : ℂ) r₀ θ)⁻¹ := fun θ ↦ by
    rw [circleMap, circleMap, mul_comm (φ θ : ℂ) Complex.I, ← hu_eq_exp θ]
    have hze : (c₀ : ℂ) + (r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
      simpa [circleMap, mul_comm Complex.I] using hz_ne θ
    have hden_ne := hdenom_ne θ
    rw [show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring]
    dsimp [c₁, r₁, u, t, a, b] at hden_ne ⊢
    push_cast at hden_ne ⊢
    field_simp [Complex.ofReal_ne_zero.mpr hc₀.ne', (by exact_mod_cast ha.ne' : (c₀ : ℂ) - r₀ ≠ 0),
      (by exact_mod_cast hb.ne' : (c₀ : ℂ) + r₀ ≠ 0), hze, hden_ne]
    ring
  have hderiv_inv : ∀ θ : ℝ,
      deriv (circleMap (c₁ : ℂ) r₁) (φ θ) * (φ' θ : ℂ) =
        -((circleMap (c₀ : ℂ) r₀ θ)⁻¹ ^ 2 * deriv (circleMap (c₀ : ℂ) r₀) θ) := fun θ ↦ by
    have hL : HasDerivAt (fun s : ℝ ↦ circleMap (c₁ : ℂ) r₁ (φ s))
        (deriv (circleMap (c₁ : ℂ) r₁) (φ θ) * (φ' θ : ℂ)) θ := by
      simpa [deriv_circleMap, Complex.real_smul, mul_comm, Function.comp_def] using
        (hasDerivAt_circleMap (c₁ : ℂ) r₁ (φ θ)).scomp θ (hφ_deriv θ)
    have hR : HasDerivAt (fun s : ℝ ↦ (circleMap (c₀ : ℂ) r₀ s)⁻¹)
        (-((circleMap (c₀ : ℂ) r₀ θ)⁻¹ ^ 2 * deriv (circleMap (c₀ : ℂ) r₀) θ)) θ := by
      convert (hasDerivAt_circleMap (c₀ : ℂ) r₀ θ).inv (hz_ne θ) using 1
      rw [deriv_circleMap]; ring
    rw [show (fun s : ℝ ↦ circleMap (c₁ : ℂ) r₁ (φ s)) =
      (fun s : ℝ ↦ (circleMap (c₀ : ℂ) r₀ s)⁻¹) from funext hcircle_inv] at hL
    exact hL.unique hR
  set F : ℝ → ℂ := fun ψ ↦ deriv (circleMap (c₁ : ℂ) r₁) ψ * g (circleMap (c₁ : ℂ) r₁ ψ)
  have hF_cont : Continuous F := (continuous_deriv_circleMap (c₁ : ℂ) r₁).mul
    (hg.comp_continuous (continuous_circleMap (c₁ : ℂ) r₁) fun ψ ↦ by
      simp [circleMap, abs_of_pos hr₁])
  have hF_per : Function.Periodic F (2 * Real.pi) := fun ψ ↦ by
    dsimp [F]; simp [deriv_circleMap, circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
  have hsubst : (∫ θ in (0 : ℝ)..(2 * Real.pi), F (φ θ) * (φ' θ : ℂ)) =
      ∫ ψ in (φ 0)..(φ (2 * Real.pi)), F ψ := by
    have hintL : IntervalIntegrable (fun θ : ℝ ↦ F (φ θ) * (φ' θ : ℂ)) volume 0 (2 * Real.pi) :=
      ((hF_cont.comp (continuous_iff_continuousAt.mpr fun s ↦ (hφ_deriv s).continuousAt)).mul
        (Complex.continuous_ofReal.comp hφ'_cont)).intervalIntegrable _ _
    have hintR : IntervalIntegrable F volume (φ 0) (φ (2 * Real.pi)) :=
      hF_cont.intervalIntegrable _ _
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
        ← Complex.reCLM.intervalIntegral_comp_comm hintL,
        ← Complex.reCLM.intervalIntegral_comp_comm hintR]
      simpa [Complex.reCLM_apply, Complex.mul_re] using intervalIntegral.integral_comp_mul_deriv
        (f := φ) (f' := φ') (g := fun ψ ↦ (F ψ).re) (a := 0) (b := 2 * Real.pi)
        (fun s _ ↦ hφ_deriv s) hφ'_cont.continuousOn (Complex.continuous_re.comp hF_cont)
    · rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
        ← Complex.imCLM.intervalIntegral_comp_comm hintL,
        ← Complex.imCLM.intervalIntegral_comp_comm hintR]
      simpa [Complex.imCLM_apply, Complex.mul_im] using intervalIntegral.integral_comp_mul_deriv
        (f := φ) (f' := φ') (g := fun ψ ↦ (F ψ).im) (a := 0) (b := 2 * Real.pi)
        (fun s _ ↦ hφ_deriv s) hφ'_cont.continuousOn (Complex.continuous_im.comp hF_cont)
  have hper_eq : (∫ ψ in (φ 0)..(φ (2 * Real.pi)), F ψ) = ∫ ψ in (0 : ℝ)..(2 * Real.pi), F ψ := by
    rw [show φ 0 = Real.pi by simp [φ], hφ_two_pi,
      show (3 * Real.pi : ℝ) = Real.pi + 2 * Real.pi by ring]
    simpa using hF_per.intervalIntegral_add_eq Real.pi 0
  calc (∮ α in C((c₁ : ℂ), r₁), g α)
      = ∫ ψ in (0 : ℝ)..(2 * Real.pi), F ψ := by simp [circleIntegral, F, smul_eq_mul]
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), F (φ θ) * (φ' θ : ℂ) := (hsubst.trans hper_eq).symm
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), -(deriv (circleMap (c₀ : ℂ) r₀) θ •
          (g (circleMap (c₀ : ℂ) r₀ θ)⁻¹ * ((circleMap (c₀ : ℂ) r₀ θ)⁻¹) ^ 2)) := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          dsimp [F]
          rw [hcircle_inv θ, show deriv (circleMap (c₁ : ℂ) r₁) (φ θ) *
              g (circleMap (c₀ : ℂ) r₀ θ)⁻¹ * (φ' θ : ℂ) = g (circleMap (c₀ : ℂ) r₀ θ)⁻¹ *
                (deriv (circleMap (c₁ : ℂ) r₁) (φ θ) * (φ' θ : ℂ)) by ring, hderiv_inv θ]
          ring
    _ = -(∮ z in C((c₀ : ℂ), r₀), g z⁻¹ * (z⁻¹) ^ 2) := by
          rw [intervalIntegral.integral_neg, circleIntegral]

/-! ### Part 4: Hermitian matrix pencil Pick function and resolvent contour positivity -/

private lemma charpoly_smul_roots (A : Matrix ι ι ℂ) {w : ℂ} (hw : w ≠ 0) :
    (w • A).charpoly.roots = A.charpoly.roots.map (fun α ↦ w * α) := by
  have hcard : A.charpoly.roots.card = Fintype.card ι :=
    (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly)).trans
      A.charpoly_natDegree_eq_dim
  have hprod_scale : ∀ (s : Multiset ℂ) (ζ : ℂ),
      w ^ s.card * (s.map (fun α ↦ w⁻¹ * ζ - α)).prod = (s.map (fun α ↦ ζ - w * α)).prod := by
    intro s ζ
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
      rw [mul_mul_mul_comm, ih, mul_sub, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
  have hpoly : (w • A).charpoly =
      ((A.charpoly.roots.map (fun α ↦ w * α)).map (fun β ↦ X - C β)).prod := by
    apply Polynomial.funext; intro ζ
    have hL : (w • A).charpoly.eval ζ = w ^ Fintype.card ι * A.charpoly.eval (w⁻¹ * ζ) := by
      rw [charpoly_eval_eq_det_smul_sub, charpoly_eval_eq_det_smul_sub, ← Matrix.det_smul]
      congr 1
      rw [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
    rw [hL, ← hcard, charpoly_eq_prod_roots A, Polynomial.eval_multiset_prod,
      Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    simpa [Function.comp_def] using hprod_scale A.charpoly.roots ζ
  rw [hpoly, Polynomial.roots_multiset_prod_X_sub_C]

private lemma not_real_root_pencil {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (hXdet : IsUnit X.det) {w : ℂ} (hw : 0 < w.im) (η : ℝ) :
    (η : ℂ) ∉ ((w • (1 : Matrix ι ι ℂ) - Y) * X⁻¹).charpoly.roots := by
  intro hmem
  have hdet0 : ((η : ℂ) • (1 : Matrix ι ι ℂ) - (w • (1 : Matrix ι ι ℂ) - Y) * X⁻¹).det = 0 := by
    rw [← charpoly_eval_eq_det_smul_sub]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hmem
  have hmul0 :
      (((η : ℂ) • (1 : Matrix ι ι ℂ) - (w • (1 : Matrix ι ι ℂ) - Y) * X⁻¹) * X).det = 0 := by
    rw [Matrix.det_mul, hdet0, zero_mul]
  rw [show ((η : ℂ) • (1 : Matrix ι ι ℂ) - (w • (1 : Matrix ι ι ℂ) - Y) * X⁻¹) * X =
      -(w • (1 : Matrix ι ι ℂ) - (Y + (η : ℂ) • X)) by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul X hXdet, Matrix.mul_one]; abel,
    Matrix.det_neg, mul_eq_zero] at hmul0
  have hdetH : (w • (1 : Matrix ι ι ℂ) - (Y + (η : ℂ) • X)).det = 0 :=
    hmul0.resolve_left (pow_ne_zero _ (by norm_num))
  have hH : (Y + (η : ℂ) • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hY.eq, hX.eq]
  have hw_root : w ∈ (Y + (η : ℂ) • X).charpoly.roots := by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def,
      charpoly_eval_eq_det_smul_sub]
    exact hdetH
  rw [IsHermitian.charpoly_roots_eq_map_eigenvalues hH] at hw_root
  rcases Multiset.mem_map.mp hw_root with ⟨i, _, hi⟩
  linarith [show w.im = 0 by rw [← hi]; simp]

private lemma im_circleIntegral_pencil_eq_zero_of_real
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hXdet : IsUnit X.det)
    {c₁ r₁ : ℝ} (hr₁ : 0 < r₁) (s : ℝ)
    (havoid : ∀ α ∈ ((1 - (s : ℂ) • Y) * X⁻¹).charpoly.roots, α ∉ Metric.sphere (c₁ : ℂ) r₁) :
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ α in C((c₁ : ℂ), r₁),
        α * ((α • (1 : Matrix ι ι ℂ) - (1 - (s : ℂ) • Y) * X⁻¹)⁻¹).trace).im = 0 := by
  set N : Matrix ι ι ℂ := (1 - (s : ℂ) • Y) * X⁻¹
  have hNh : Nᴴ = X⁻¹ * N * X := by
    dsimp [N]
    simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, hX.eq, hY.eq, Matrix.mul_assoc, Matrix.nonsing_inv_mul X hXdet]
  have htrace_conj : ∀ α ∈ Metric.sphere (c₁ : ℂ) r₁,
      starRingEnd ℂ (((α • (1 : Matrix ι ι ℂ) - N)⁻¹).trace) =
        (((starRingEnd ℂ α) • (1 : Matrix ι ι ℂ) - N)⁻¹).trace := fun α hα ↦ by
    have hα_conj_mem : starRingEnd ℂ α ∈ Metric.sphere (c₁ : ℂ) r₁ := by
      have h1 : ‖starRingEnd ℂ α - (c₁ : ℂ)‖ = ‖α - (c₁ : ℂ)‖ := by
        simpa [map_sub] using Complex.norm_conj (α - (c₁ : ℂ))
      simpa [Metric.mem_sphere, dist_eq_norm, h1] using hα
    have hu' : IsUnit ((starRingEnd ℂ α) • (1 : Matrix ι ι ℂ) - N).det :=
      (notMem_charpoly_roots_iff_isUnit_det N (starRingEnd ℂ α)).mp
        fun hm ↦ havoid _ hm hα_conj_mem
    have hinv_conj : ((starRingEnd ℂ α) • (1 : Matrix ι ι ℂ) - Nᴴ)⁻¹ =
        X⁻¹ * ((starRingEnd ℂ α) • (1 : Matrix ι ι ℂ) - N)⁻¹ * X := by
      rw [show (starRingEnd ℂ α) • (1 : Matrix ι ι ℂ) - Nᴴ =
          X⁻¹ * ((starRingEnd ℂ α) • (1 : Matrix ι ι ℂ) - N) * X by
        rw [hNh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.nonsing_inv_mul X hXdet]]
      refine Matrix.inv_eq_left_inv ?_
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc X X⁻¹, Matrix.mul_nonsing_inv X hXdet, Matrix.one_mul,
        ← Matrix.mul_assoc _ ((starRingEnd ℂ α) • (1 : Matrix ι ι ℂ) - N),
        Matrix.nonsing_inv_mul _ hu', Matrix.one_mul, Matrix.nonsing_inv_mul X hXdet]
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, hinv_conj, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv X hXdet,
      Matrix.one_mul]
  set g : ℂ → ℂ := fun α ↦ α * ((α • (1 : Matrix ι ι ℂ) - N)⁻¹).trace
  have hg_cont : ContinuousOn g (Metric.sphere (c₁ : ℂ) r₁) :=
    continuousOn_id.mul ((LinearMap.continuous_of_finiteDimensional
      (Matrix.traceLinearMap ι ℂ ℂ)).comp_continuousOn fun α hα ↦
      (continuousAt_inv_smul_sub N
        ((notMem_charpoly_roots_iff_isUnit_det N α).mp fun hm ↦ havoid α hm hα)).continuousWithinAt)
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ deriv (circleMap (c₁ : ℂ) r₁) θ • g (circleMap (c₁ : ℂ) r₁ θ))
      volume 0 (2 * Real.pi) :=
    ((continuous_deriv_circleMap (c₁ : ℂ) r₁).smul
      (hg_cont.comp_continuous (continuous_circleMap (c₁ : ℂ) r₁)
        (fun θ ↦ by simp [circleMap, abs_of_pos hr₁]))).intervalIntegrable _ _
  apply Complex.conj_eq_iff_im.mp
  rw [map_mul, map_inv₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, inv_neg, circleIntegral]
  change _ * Complex.conjCLE.toContinuousLinearMap _ = _
  rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint]
  have hpt : (fun θ : ℝ ↦ Complex.conjCLE.toContinuousLinearMap
      (deriv (circleMap (c₁ : ℂ) r₁) θ • g (circleMap (c₁ : ℂ) r₁ θ))) =
      fun θ : ℝ ↦ -(deriv (circleMap (c₁ : ℂ) r₁) (2 * Real.pi - θ) •
        g (circleMap (c₁ : ℂ) r₁ (2 * Real.pi - θ))) := by
    funext θ
    have hexp : Complex.exp (-(↑θ * Complex.I)) = Complex.exp (↑(2 * Real.pi - θ) * Complex.I) := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
        show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg]
    have hcm : starRingEnd ℂ (circleMap (c₁ : ℂ) r₁ θ) =
        circleMap (c₁ : ℂ) r₁ (2 * Real.pi - θ) := by
      simp only [circleMap, map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        Complex.conj_I, mul_neg, hexp]
    have hdm : starRingEnd ℂ (deriv (circleMap (c₁ : ℂ) r₁) θ) =
        -deriv (circleMap (c₁ : ℂ) r₁) (2 * Real.pi - θ) := by
      simp only [deriv_circleMap, circleMap, zero_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I, ← Complex.exp_conj, mul_neg, hexp]
    change starRingEnd ℂ (deriv (circleMap (c₁ : ℂ) r₁) θ * g (circleMap (c₁ : ℂ) r₁ θ)) = _
    rw [map_mul, hdm, show starRingEnd ℂ (g (circleMap (c₁ : ℂ) r₁ θ)) =
      g (circleMap (c₁ : ℂ) r₁ (2 * Real.pi - θ)) by
      dsimp [g]; rw [map_mul, htrace_conj _ (by simp [circleMap, abs_of_pos hr₁]), hcm]]
    simp [smul_eq_mul]
  rw [hpt, intervalIntegral.integral_neg, neg_mul_neg]
  congr 1
  simpa [circleIntegral] using intervalIntegral.integral_comp_sub_left
    (fun ψ : ℝ ↦ deriv (circleMap (c₁ : ℂ) r₁) ψ • g (circleMap (c₁ : ℂ) r₁ ψ))
    (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)

private lemma isPreconnected_upperHalfPlane_exterior {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    IsPreconnected {w : ℂ | 0 < w.im ∧ R₀ < ‖w‖} := by
  have heq : {w : ℂ | 0 < w.im ∧ R₀ < ‖w‖} =
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (Complex.I * p.2)) ''
        (Set.Ioi R₀ ×ˢ Set.Ioo 0 Real.pi) := by
    ext w; constructor
    · rintro ⟨him, hnorm⟩
      have hsin_pos : 0 < Real.sin w.arg := by
        rw [Complex.sin_arg]; exact div_pos him (lt_of_le_of_lt hR₀ hnorm)
      refine ⟨(‖w‖, w.arg), ⟨hnorm, ?_, lt_of_le_of_ne (Complex.arg_le_pi w) fun hpi ↦ by
        dsimp only at hpi; rw [hpi, Real.sin_pi] at hsin_pos; linarith⟩, by
        dsimp only; rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]⟩
      by_contra hle; push Not at hle
      linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg w).le]
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ0, hθpi⟩, rfl⟩
      dsimp only at hr hθ0 hθpi ⊢
      have hr0 : 0 < r := lt_of_le_of_lt hR₀ hr
      refine ⟨?_, ?_⟩
      · rw [mul_comm Complex.I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr
  rw [heq]
  exact ((convex_Ioi R₀).isPreconnected.prod (convex_Ioo 0 Real.pi).isPreconnected).image _
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (p.1 : ℂ) * Complex.exp (Complex.I * p.2)).continuousOn

private lemma hasSum_nevanlinna_tail {rho : Measure ℝ} [IsFiniteMeasure rho]
    {R₁ : ℝ} (hR₁ : 0 < R₁) (b c_const : ℝ) :
    let d : ℕ → ℂ := fun m ↦
      match m with
      | 0 => (b : ℂ)
      | 1 => (c_const : ℂ) - ∫ x in Set.Icc (-R₁) R₁, (x : ℂ) ∂rho
      | j + 2 => -(∫ x in Set.Icc (-R₁) R₁, (x : ℂ) ^ j * (1 + (x : ℂ) ^ 2) ∂rho)
    ∀ s ∈ Metric.ball (0 : ℂ) R₁⁻¹,
      HasSum (fun m : ℕ ↦ s ^ m * d m)
        ((b : ℂ) + ((c_const : ℂ) - ∫ x in Set.Icc (-R₁) R₁, (x : ℂ) ∂rho) * s -
          ∫ x in Set.Icc (-R₁) R₁,
            s ^ 2 * (1 + (x : ℂ) ^ 2) / (1 - s * (x : ℂ)) ∂rho) := by
  intro d s hs
  have hs_lt : ‖s‖ < R₁⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hs
  set q : ℝ := ‖s‖ * R₁
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt : q < 1 := (mul_lt_mul_of_pos_right hs_lt hR₁).trans_eq (inv_mul_cancel₀ hR₁.ne')
  set μ : Measure ℝ := rho.restrict (Set.Icc (-R₁) R₁)
  set C₀ : ℝ := ‖s‖ ^ 2 * (1 + R₁ ^ 2)
  set bnd : ℕ → ℝ → ℝ := fun j _ ↦ C₀ * q ^ j
  have hbound : ∀ j : ℕ, ∀ᵐ (x : ℝ) ∂μ,
      ‖s ^ (j + 2) * ((x : ℂ) ^ j * (1 + (x : ℂ) ^ 2))‖ ≤ bnd j x := fun j ↦ by
    filter_upwards [ae_restrict_mem (μ := rho) measurableSet_Icc] with x hx
    have hx_le : |x| ≤ R₁ := abs_le.mpr hx
    have hx1 : ‖(1 : ℂ) + (x : ℂ) ^ 2‖ ≤ 1 + R₁ ^ 2 := by
      rw [show (1 : ℂ) + (x : ℂ) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [show x ^ 2 ≤ R₁ ^ 2 by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx_le 2]
    calc ‖s ^ (j + 2) * ((x : ℂ) ^ j * (1 + (x : ℂ) ^ 2))‖
        = ‖s‖ ^ 2 * ‖(1 : ℂ) + (x : ℂ) ^ 2‖ * (‖s‖ * |x|) ^ j := by
            rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              pow_add, mul_pow]; ring
      _ ≤ C₀ * q ^ j := mul_le_mul (mul_le_mul_of_nonneg_left hx1 (sq_nonneg _))
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hx_le (norm_nonneg s)) j)
            (by positivity) (by dsimp [C₀]; positivity)
  have hpt : ∀ᵐ (x : ℝ) ∂μ,
      HasSum (fun j : ℕ ↦ s ^ (j + 2) * ((x : ℂ) ^ j * (1 + (x : ℂ) ^ 2)))
        (s ^ 2 * (1 + (x : ℂ) ^ 2) / (1 - s * (x : ℂ))) := by
    filter_upwards [ae_restrict_mem (μ := rho) measurableSet_Icc] with x hx
    have hsx_lt : ‖s * (x : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (norm_nonneg s)).trans_lt hq_lt
    refine ((hasSum_geometric_of_norm_lt_one hsx_lt).mul_left
      (s ^ 2 * (1 + (x : ℂ) ^ 2))).congr_fun fun j ↦ ?_
    rw [mul_pow, pow_add]; ring
  have hdom : HasSum
      (fun j : ℕ ↦ ∫ x in Set.Icc (-R₁) R₁, s ^ (j + 2) * ((x : ℂ) ^ j * (1 + (x : ℂ) ^ 2)) ∂rho)
      (∫ x in Set.Icc (-R₁) R₁, s ^ 2 * (1 + (x : ℂ) ^ 2) / (1 - s * (x : ℂ)) ∂rho) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence bnd
      (fun j ↦ (by fun_prop : Continuous fun x : ℝ ↦
        s ^ (j + 2) * ((x : ℂ) ^ j * (1 + (x : ℂ) ^ 2))).aestronglyMeasurable) hbound
      (ae_of_all _ fun _ ↦ (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left C₀) ?_ hpt
    simpa [bnd, tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt] using
      (integrable_const (C₀ * (1 - q)⁻¹) : Integrable (fun _ : ℝ ↦ C₀ * (1 - q)⁻¹) μ)
  have htail : HasSum (fun j : ℕ ↦ s ^ (j + 2) * d (j + 2))
      (-(∫ x in Set.Icc (-R₁) R₁, s ^ 2 * (1 + (x : ℂ) ^ 2) / (1 - s * (x : ℂ)) ∂rho)) :=
    hdom.neg.congr_fun fun j ↦ by dsimp [d]; rw [MeasureTheory.integral_const_mul, mul_neg]
  rw [← hasSum_nat_add_iff' 2]
  have hfin : ∑ i ∈ Finset.range 2, s ^ i * d i =
      (b : ℂ) + ((c_const : ℂ) - ∫ x in Set.Icc (-R₁) R₁, (x : ℂ) ∂rho) * s := by
    simp [Finset.sum_range_succ, d, mul_comm]
  rw [hfin]; convert htail using 1; ring

end Helpers

/-- **Pick-function positivity of Hermitian pencil resolvent contour integrals.**
For Hermitian matrices `X, Y : Matrix ι ι ℂ` with `IsUnit X.det`, any circle `C(c₀, r₀)` in the
open right half-plane (`0 < r₀`, `0 < c₀ - r₀`) enclosing every positive eigenvalue of `X`, and
every `k ≥ 1`, the real part of the normalized contour integral
`(2πi)⁻¹ ∮_{C(c₀, r₀)} z^(2k - 2) tr(((z • 1 - X)⁻¹ * Y)^(2k)) dz` is nonnegative. -/
theorem re_circleIntegral_resolvent_pow_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hXdet : IsUnit X.det) {c₀ r₀ : ℝ} (hr₀ : 0 < r₀) (hpos : 0 < c₀ - r₀)
    (heigs : ∀ i, 0 < hX.eigenvalues i → (hX.eigenvalues i : ℂ) ∈ Metric.ball (c₀ : ℂ) r₀)
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ Complex.re ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C((c₀ : ℂ), r₀),
        z ^ (2 * k - 2) * (((z • (1 : Matrix ι ι ℂ) - X)⁻¹ * Y) ^ (2 * k)).trace) := by
  classical
  -- Step 1: Upper-half-plane root sum `S_plus` of the pencil `M w = (w • 1 - Y) * X⁻¹`
  set M : ℂ → Matrix ι ι ℂ := fun w ↦ (w • (1 : Matrix ι ι ℂ) - Y) * X⁻¹
  set S_plus : ℂ → ℂ := fun w ↦ ((M w).charpoly.roots.filter (fun z : ℂ ↦ 0 < z.im)).sum
  have hS_im : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (S_plus w).im := fun w _ ↦ by
    have hsum_im : ∀ s : Multiset ℂ, (∀ z ∈ s, 0 ≤ z.im) → 0 ≤ s.sum.im := fun s hs ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.sum_cons, Complex.add_im]
        exact add_nonneg (hs a (Multiset.mem_cons_self a s))
          (ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz))
    exact hsum_im _ fun z hz ↦ (Multiset.mem_filter.mp hz).2.le
  have hS_diff : DifferentiableOn ℂ S_plus UpperHalfPlane.upperHalfPlaneSet := fun w₀ hw₀ ↦ by
    have hw₀_im : 0 < w₀.im := hw₀
    set upRoots : Finset ℂ := ((M w₀).charpoly.roots.filter (fun z : ℂ ↦ 0 < z.im)).toFinset
    set y₀ : ℝ := if h : upRoots.Nonempty then (upRoots.inf' h (fun z ↦ z.im)) / 2 else 1
    have hy₀_pos : 0 < y₀ := by
      dsimp [y₀]; split_ifs with h
      · linarith [(Finset.lt_inf'_iff h).mpr fun z hz ↦
          (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2]
      · exact zero_lt_one
    have hy₀_lt : ∀ z ∈ (M w₀).charpoly.roots, 0 < z.im → 2 * y₀ ≤ z.im := fun z hz hzim ↦ by
      have hz_mem : z ∈ upRoots := Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hz, hzim⟩)
      have hne : upRoots.Nonempty := ⟨z, hz_mem⟩
      dsimp [y₀]; simp only [hne, ↓reduceDIte]; linarith [Finset.inf'_le (fun ζ : ℂ ↦ ζ.im) hz_mem]
    set B_norm : ℝ := (open scoped Matrix.Norms.L2Operator in ‖M w₀‖) + 1
    set R_c : ℝ := max (y₀ + 1) (B_norm ^ 2 / (2 * y₀) + 1)
    set rad : ℝ := R_c - y₀
    have hrad_pos : 0 < rad := by linarith [le_max_left (y₀ + 1) (B_norm ^ 2 / (2 * y₀) + 1)]
    set c_up : ℂ := Complex.I * (R_c : ℂ)
    have hball_im : ∀ z ∈ Metric.closedBall c_up rad, y₀ ≤ z.im := fun z hz ↦ by
      have hd : ‖z - c_up‖ ≤ rad := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.im - R_c| ≤ rad := by
        simpa [c_up] using (Complex.abs_im_le_norm (z - c_up)).trans hd
      linarith [(abs_le.mp hre).1]
    set U_loc : Set ℂ := Metric.ball c_up rad ∪ {z : ℂ | z.im < 0}
    have hroots_U : ∀ η ∈ (M w₀).charpoly.roots, η ∈ U_loc := fun η hη ↦ by
      rcases lt_trichotomy η.im 0 with hneg | hzero | hpos_im
      · exact Or.inr hneg
      · exact absurd ((Complex.ext rfl (by simp [hzero]) : η = (η.re : ℂ)) ▸ hη)
          (not_real_root_pencil hX hY hXdet hw₀_im η.re)
      · left; rw [Metric.mem_ball, dist_eq_norm]
        have hη_im : 2 * y₀ ≤ η.im := hy₀_lt η hη hpos_im
        have hη_norm : ‖η‖ ≤ B_norm :=
          (norm_le_l2_opNorm_of_mem_charpoly_roots (M w₀) hη).trans (by dsimp [B_norm]; linarith)
        have h1 : ‖η - c_up‖ ^ 2 = ‖η‖ ^ 2 - 2 * R_c * η.im + R_c ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply]; simp [c_up]; ring
        have h2 : B_norm ^ 2 < 2 * R_c * y₀ := by
          have h4 := mul_le_mul_of_nonneg_right
            (le_max_right (y₀ + 1) (B_norm ^ 2 / (2 * y₀) + 1) : _ ≤ R_c)
            (by positivity : (0 : ℝ) ≤ 2 * y₀)
          have h5 : (B_norm ^ 2 / (2 * y₀) + 1) * (2 * y₀) = B_norm ^ 2 + 2 * y₀ := by field_simp
          linarith
        have h3 : ‖η‖ ^ 2 ≤ B_norm ^ 2 := pow_le_pow_left₀ (norm_nonneg η) hη_norm 2
        nlinarith [norm_nonneg (η - c_up)]
    obtain ⟨δ₁, hδ₁, hpert⟩ := exists_ball_roots_subset_of_isOpen (M w₀) X⁻¹
      (Metric.isOpen_ball.union (isOpen_lt Complex.continuous_im continuous_const)) hroots_U
    have havoid_U : ∀ {A : Matrix ι ι ℂ}, (∀ η ∈ A.charpoly.roots, η ∈ U_loc) →
        ∀ η ∈ A.charpoly.roots, η ∉ Metric.sphere c_up rad := fun hU η hη hsph ↦
      (hU η hη).elim (fun hb ↦ (ne_of_lt (Metric.mem_ball.mp hb)) (Metric.mem_sphere.mp hsph))
        (fun (hn : η.im < 0) ↦ by linarith [hball_im η (Metric.sphere_subset_closedBall hsph)])
    have havoid₀ : ∀ ζ ∈ Metric.sphere c_up rad, IsUnit (ζ • (1 : Matrix ι ι ℂ) - M w₀).det :=
      fun ζ hζ ↦ (notMem_charpoly_roots_iff_isUnit_det _ _).mp fun h ↦ havoid_U hroots_U ζ h hζ
    obtain ⟨ε₁, hε₁, _, hsum₁⟩ := exists_hasSum_circleIntegral_resolvent_trace
      (M w₀) X⁻¹ hrad_pos havoid₀ continuousOn_id
    have hS_eq : ∀ w ∈ Metric.ball w₀ (min δ₁ ε₁),
        S_plus w = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ ζ in C(c_up, rad),
            ζ * ((ζ • (1 : Matrix ι ι ℂ) - (M w₀ + (w - w₀) • X⁻¹))⁻¹).trace := fun w hw ↦ by
      have hMw : M w = M w₀ + (w - w₀) • X⁻¹ := by
        dsimp [M]; rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.one_mul, sub_smul]; abel
      have hroots_w : ∀ η ∈ (M w).charpoly.roots, η ∈ U_loc := by
        rw [hMw]; exact hpert (w - w₀) (by
          simpa [Metric.mem_ball, dist_eq_norm] using
            lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))
      rw [← hMw]
      have hci := circleIntegral_mul_trace_inv_smul_sub (M w) hrad_pos (havoid_U hroots_w)
        differentiableOn_id
      simp only [id_eq, Multiset.map_id'] at hci; rw [hci]
      exact congrArg Multiset.sum (Multiset.filter_congr fun η hη ↦ ⟨fun him ↦
        (hroots_w η hη).resolve_right (fun (hneg : η.im < 0) ↦ by linarith),
        fun hball ↦ by linarith [hball_im η (Metric.ball_subset_closedBall hball)]⟩)
    have hdiff_g : DifferentiableAt ℂ (fun u : ℂ ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C(c_up, rad), ζ * ((ζ • (1 : Matrix ι ι ℂ) - (M w₀ + u • X⁻¹))⁻¹).trace) 0 :=
      ((analyticOnNhd_of_hasSum_ball hε₁ hsum₁) 0 (Metric.mem_ball_self hε₁)).differentiableAt
    have hdiff_shift : DifferentiableAt ℂ (fun w : ℂ ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C(c_up, rad),
          ζ * ((ζ • (1 : Matrix ι ι ℂ) - (M w₀ + (w - w₀) • X⁻¹))⁻¹).trace) w₀ := by
      simpa [Function.comp_def] using DifferentiableAt.comp w₀ (by simpa using hdiff_g)
        (differentiableAt_id.sub (differentiableAt_const w₀))
    exact (hdiff_shift.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Metric.ball_mem_nhds w₀ (lt_min hδ₁ hε₁)) hS_eq)).differentiableWithinAt
  -- Step 2: Nevanlinna representation and compact support of `rho`
  obtain ⟨rho, b_lin, hrho_fin, _, hrep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hS_diff hS_im
  let _ := hrho_fin
  set a : ℝ := c₀ - r₀; set b_end : ℝ := c₀ + r₀
  have ha : 0 < a := hpos; have hb_end : 0 < b_end := by linarith
  set c₁ : ℝ := (a⁻¹ + b_end⁻¹) / 2; set r₁ : ℝ := (a⁻¹ - b_end⁻¹) / 2
  have hr₁ : 0 < r₁ := by have := inv_strictAnti₀ ha (by linarith : a < b_end); dsimp [r₁]; linarith
  set N : ℂ → Matrix ι ι ℂ := fun s ↦ (1 - s • Y) * X⁻¹
  set φ₁ : ℂ → ℂ := fun s ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ α in C((c₁ : ℂ), r₁), α * ((α • (1 : Matrix ι ι ℂ) - N s)⁻¹).trace
  have hN_lin : ∀ s : ℂ, N s = X⁻¹ + s • (-(Y * X⁻¹)) := fun s ↦ by
    dsimp [N]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, smul_neg, sub_eq_add_neg]
  have hXinv_roots : ∀ α ∈ X⁻¹.charpoly.roots,
      α ∈ Metric.ball (c₁ : ℂ) r₁ ∪ {z : ℂ | z.re < 0} := fun α hα ↦ by
    have hdet0 : (α • (1 : Matrix ι ι ℂ) - X⁻¹).det = 0 := by
      rw [← charpoly_eval_eq_det_smul_sub]
      exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hα
    have hα_ne : α ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, zero_sub, Matrix.det_neg, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv'] at hdet0
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero hXdet.ne_zero) hdet0
    have hinv_root : α⁻¹ ∈ X.charpoly.roots := by
      rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def,
        charpoly_eval_eq_det_smul_sub]
      have h1 : ((α • (1 : Matrix ι ι ℂ) - X⁻¹) * X).det = 0 := by
        rw [Matrix.det_mul, hdet0, zero_mul]
      rw [show (α • (1 : Matrix ι ι ℂ) - X⁻¹) * X = (-α) • (α⁻¹ • (1 : Matrix ι ι ℂ) - X) by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.nonsing_inv_mul X hXdet,
            smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hα_ne, neg_one_smul, neg_smul,
            sub_neg_eq_add]; abel, Matrix.det_smul, mul_eq_zero] at h1
      exact h1.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hα_ne))
    rw [IsHermitian.charpoly_roots_eq_map_eigenvalues hX] at hinv_root
    rcases Multiset.mem_map.mp hinv_root with ⟨i, _, hi⟩
    have hlam_ne : hX.eigenvalues i ≠ 0 := fun h0 ↦ hXdet.ne_zero (by
      rw [hX.det_eq_prod_eigenvalues]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]))
    have hα_eq : α = ((hX.eigenvalues i)⁻¹ : ℂ) := by simpa using (congrArg Inv.inv hi).symm
    rcases lt_or_gt_of_ne hlam_ne with hneg | hpos_lam
    · right; change α.re < 0
      rw [hα_eq, ← Complex.ofReal_inv, Complex.ofReal_re]; exact inv_lt_zero.mpr hneg
    · left
      have hmem := heigs i hpos_lam
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt] at hmem
      have hinv1 := inv_strictAnti₀ hpos_lam (by dsimp [b_end]; linarith : hX.eigenvalues i < b_end)
      have hinv2 := inv_strictAnti₀ ha (by dsimp [a]; linarith : a < hX.eigenvalues i)
      rw [hα_eq, ← Complex.ofReal_inv, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      dsimp [c₁, r₁]; constructor <;> linarith
  obtain ⟨δ_N, hδ_N, hN_roots⟩ := exists_ball_roots_subset_of_isOpen X⁻¹ (-(Y * X⁻¹))
    (Metric.isOpen_ball.union (isOpen_lt Complex.continuous_re continuous_const)) hXinv_roots
  have hball1_re : ∀ α ∈ Metric.closedBall (c₁ : ℂ) r₁, 0 < α.re := fun α hα ↦ by
    have hd : ‖α - (c₁ : ℂ)‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hα
    have hre : |α.re - c₁| ≤ r₁ := by simpa using (Complex.abs_re_le_norm (α - (c₁ : ℂ))).trans hd
    have hc₁_sub : 0 < c₁ - r₁ := by
      rw [show c₁ - r₁ = b_end⁻¹ by dsimp [c₁, r₁]; ring]; exact inv_pos.mpr hb_end
    linarith [(abs_le.mp hre).1]
  have havoid_C1 : ∀ {A : Matrix ι ι ℂ},
      (∀ α ∈ A.charpoly.roots, α ∈ Metric.ball (c₁ : ℂ) r₁ ∪ {z : ℂ | z.re < 0}) →
      ∀ α ∈ A.charpoly.roots, α ∉ Metric.sphere (c₁ : ℂ) r₁ := fun hU α hα hsph ↦
    (hU α hα).elim (fun hb ↦ (ne_of_lt (Metric.mem_ball.mp hb)) (Metric.mem_sphere.mp hsph))
      (fun (hn : α.re < 0) ↦ by linarith [hball1_re α (Metric.sphere_subset_closedBall hsph)])
  have hXinv_avoid : ∀ α ∈ Metric.sphere (c₁ : ℂ) r₁, IsUnit (α • (1 : Matrix ι ι ℂ) - X⁻¹).det :=
    fun α hα ↦ (notMem_charpoly_roots_iff_isUnit_det _ _).mp fun h ↦ havoid_C1 hXinv_roots α h hα
  obtain ⟨ε_N, hε_N, _, hφ₁_sum⟩ := exists_hasSum_circleIntegral_resolvent_trace
    X⁻¹ (-(Y * X⁻¹)) hr₁ hXinv_avoid continuousOn_id
  set ε₀ : ℝ := min δ_N ε_N
  have hε₀ : 0 < ε₀ := lt_min hδ_N hε_N
  have hφ₁_sum' : ∀ s ∈ Metric.ball (0 : ℂ) ε₀,
      HasSum (fun m : ℕ ↦ s ^ m * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ α in C((c₁ : ℂ), r₁), α *
          ((((α • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹ * (-(Y * X⁻¹))) ^ m *
            (α • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹).trace))) (φ₁ s) := fun s hs ↦ by
    simpa only [φ₁, hN_lin s, id_eq] using hφ₁_sum s (Metric.ball_subset_ball (min_le_right _ _) hs)
  have hφ₁_ana : AnalyticOnNhd ℂ φ₁ (Metric.ball (0 : ℂ) ε₀) :=
    analyticOnNhd_of_hasSum_ball hε₀ hφ₁_sum'
  set R₀ : ℝ := ε₀⁻¹
  have hR₀_pos : 0 < R₀ := inv_pos.mpr hε₀
  set S_tilde : ℂ → ℂ := fun w ↦ w * φ₁ w⁻¹
  have hS_tilde_ana : AnalyticOnNhd ℂ S_tilde {w : ℂ | R₀ < ‖w‖} := fun w (hw : R₀ < ‖w‖) ↦ by
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw; linarith
    have hwinv : w⁻¹ ∈ Metric.ball (0 : ℂ) ε₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      exact (inv_lt_comm₀ (norm_pos_iff.mpr hw_ne) hε₀).mpr hw
    exact analyticAt_id.mul ((hφ₁_ana w⁻¹ hwinv).comp (analyticAt_id.inv hw_ne))
  have hray : ∀ t : ℝ, R₀ < t → S_plus (Complex.I * (t : ℂ)) = S_tilde (Complex.I * (t : ℂ)) :=
    fun t ht ↦ by
    have ht_pos : 0 < t := lt_trans hR₀_pos ht
    set w : ℂ := Complex.I * (t : ℂ)
    have hw_ne : w ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne')
    have hwinv_mem : w⁻¹ ∈ Metric.ball (0 : ℂ) δ_N := by
      have h1 : ‖w⁻¹‖ < ε₀ := by
        rw [norm_inv, show ‖w‖ = t by simp [w, Real.norm_of_nonneg ht_pos.le]]
        exact (inv_lt_comm₀ ht_pos hε₀).mpr ht
      exact Metric.ball_subset_ball (min_le_left _ _) (mem_ball_zero_iff.mpr h1)
    have hMw_eq : M w = w • N w⁻¹ := by
      dsimp [M, N]; rw [← Matrix.smul_mul, smul_sub, smul_smul, mul_inv_cancel₀ hw_ne, one_smul]
    have hN_roots_w : ∀ α ∈ (N w⁻¹).charpoly.roots,
        α ∈ Metric.ball (c₁ : ℂ) r₁ ∪ {z : ℂ | z.re < 0} := by
      rw [hN_lin w⁻¹]; exact hN_roots w⁻¹ hwinv_mem
    have hφ₁_eq : φ₁ w⁻¹ = ((N w⁻¹).charpoly.roots.filter (· ∈ Metric.ball (c₁ : ℂ) r₁)).sum := by
      simpa [φ₁, Multiset.map_id'] using circleIntegral_mul_trace_inv_smul_sub (N w⁻¹) hr₁
        (havoid_C1 hN_roots_w) differentiableOn_id
    dsimp [S_plus, S_tilde]
    rw [hMw_eq, charpoly_smul_roots (N w⁻¹) hw_ne, Multiset.filter_map, Multiset.sum_map_mul_left,
      Multiset.map_id', hφ₁_eq]
    congr 2; refine Multiset.filter_congr fun α hα ↦ ?_
    simp only [Function.comp_apply, show (w * α).im = t * α.re by simp [w]]
    exact ⟨fun hpos' ↦ (hN_roots_w α hα).resolve_right (fun (hneg : α.re < 0) ↦ by
        linarith [pos_of_mul_pos_right hpos' ht_pos.le]),
      fun hball ↦ mul_pos ht_pos (hball1_re α (Metric.ball_subset_closedBall hball))⟩
  have hS_eq_ext : Set.EqOn S_plus S_tilde {w : ℂ | 0 < w.im ∧ R₀ < ‖w‖} := by
    set U_ext : Set ℂ := {w : ℂ | 0 < w.im ∧ R₀ < ‖w‖}
    have hU_open : IsOpen U_ext := (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_const continuous_norm)
    set z₀ : ℂ := Complex.I * ((R₀ + 1 : ℝ) : ℂ)
    have hz₀_mem : z₀ ∈ U_ext := ⟨by simp [z₀]; linarith, by
      rw [show ‖z₀‖ = R₀ + 1 by
        dsimp [z₀]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith : 0 ≤ R₀ + 1)]]
      linarith⟩
    have hfreq : ∃ᶠ w in 𝓝[≠] z₀, S_plus w = S_tilde w := by
      rw [Filter.frequently_iff]; intro s hs
      obtain ⟨u, hu_open, hz₀_u, hu_sub⟩ := mem_nhdsWithin.mp hs
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hu_open z₀ hz₀_u
      refine ⟨Complex.I * ((R₀ + 1 + δ / 2 : ℝ) : ℂ), hu_sub ⟨hball ?_, fun hEq ↦ by
        have := congrArg Complex.im hEq; simp [z₀] at this; linarith⟩, hray _ (by linarith)⟩
      rw [Metric.mem_ball, dist_eq_norm,
        show Complex.I * ((R₀ + 1 + δ / 2 : ℝ) : ℂ) - z₀ = Complex.I * ((δ / 2 : ℝ) : ℂ) by
          dsimp [z₀]; push_cast; ring,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    exact ((hS_diff.mono fun w (hw : w ∈ U_ext) ↦ hw.1).analyticOnNhd
      hU_open).eqOn_of_preconnected_of_frequently_eq
      (hS_tilde_ana.mono fun w (hw : w ∈ U_ext) ↦ hw.2)
      (isPreconnected_upperHalfPlane_exterior hR₀_pos.le) hz₀_mem hfreq
  -- Compact support of `rho` inside `[-R₁, R₁]`
  set R₁ : ℝ := R₀ + 1
  have hR₁_pos : 0 < R₁ := by linarith
  set F_comb : ℂ → ℂ := fun w ↦ if 0 < w.im then S_plus w else S_tilde w
  have hF_rep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F_comb z = (b_lin : ℂ) * z + ∫ x, TauCeti.nevanlinnaKernel z x ∂rho +
        (S_plus Complex.I).re := fun z (hz : 0 < z.im) ↦ by
    dsimp [F_comb]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]; exact hrep z hz
  have hF_eq_ext : ∀ z : ℂ, R₀ < ‖z‖ → F_comb z = S_tilde z := fun z hz ↦ by
    dsimp [F_comb]
    split_ifs with him
    · exact hS_eq_ext ⟨him, hz⟩
    · rfl
  have hF_im_zero : ∀ u : ℝ, R₀ < |u| → (F_comb (u : ℂ)).im = 0 := fun u hu ↦ by
    rw [hF_eq_ext (u : ℂ) (by simpa [Complex.norm_real, Real.norm_eq_abs] using hu)]
    have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hu; linarith
    have huinv_mem : ((u⁻¹ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ_N := by
      have h1 : ‖((u⁻¹ : ℝ) : ℂ)‖ < ε₀ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_inv]
        exact (inv_lt_comm₀ (abs_pos.mpr hu_ne) hε₀).mpr hu
      exact Metric.ball_subset_ball (min_le_left _ _) (mem_ball_zero_iff.mpr h1)
    have havoid_u := havoid_C1 (A := (1 - ((u⁻¹ : ℝ) : ℂ) • Y) * X⁻¹)
      (fun α hα ↦ hN_roots ((u⁻¹ : ℝ) : ℂ) huinv_mem α (by rwa [← hN_lin]))
    dsimp [S_tilde]
    rw [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, im_circleIntegral_pencil_eq_zero_of_real hX hY hXdet hr₁ u⁻¹ havoid_u, mul_zero]
  have hrho_Icc : ∀ a' b' : ℝ, a' < b' → (∀ u ∈ Set.Icc a' b', R₀ < |u|) →
      rho (Set.Icc a' b') = 0 := fun a' b' hab hgt ↦ by
    have hnorm : ∀ z ∈ Set.Icc a' b' ×ℂ Set.Icc (0 : ℝ) 1, R₀ < ‖z‖ := fun z hz ↦
      (hgt z.re hz.1).trans_le (Complex.abs_re_le_norm z)
    have hcont : ContinuousOn (fun z : ℂ ↦ (F_comb z).im) (Set.Icc a' b' ×ℂ Set.Icc 0 1) :=
      (Complex.continuous_im.comp_continuousOn (hS_tilde_ana.continuousOn.mono hnorm)).congr
        fun z hz ↦ by change (F_comb z).im = (S_tilde z).im; rw [hF_eq_ext z (hnorm z hz)]
    exact TauCeti.measure_Icc_eq_zero_of_eq_nevanlinnaKernel_add hF_rep hab zero_lt_one hcont
      fun u hu ↦ hF_im_zero u (hgt u hu)
  have hrho_compl : rho (Set.Icc (-R₁) R₁)ᶜ = 0 := by
    have hIoi : rho (Set.Ioi R₁) = 0 := measure_mono_null
      (show Set.Ioi R₁ ⊆ ⋃ n : ℕ, Set.Icc R₁ (R₁ + (n : ℝ) + 1) from fun x hx ↦
        let ⟨n, hn⟩ := exists_nat_gt (x - R₁); Set.mem_iUnion.mpr ⟨n, hx.le, by linarith⟩)
      (measure_iUnion_null fun n ↦ hrho_Icc R₁ (R₁ + (n : ℝ) + 1) (by linarith) fun u hu ↦ by
        rw [abs_of_pos (lt_of_lt_of_le hR₁_pos hu.1)]; linarith [hu.1])
    have hIio : rho (Set.Iio (-R₁)) = 0 := measure_mono_null
      (show Set.Iio (-R₁) ⊆ ⋃ n : ℕ, Set.Icc (-R₁ - (n : ℝ) - 1) (-R₁) from fun x hx ↦
        let ⟨n, hn⟩ := exists_nat_gt (-R₁ - x); Set.mem_iUnion.mpr ⟨n, by linarith, hx.le⟩)
      (measure_iUnion_null fun n ↦ hrho_Icc (-R₁ - (n : ℝ) - 1) (-R₁) (by linarith) fun u hu ↦ by
        rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2])
    exact measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx; exact hx)
      (measure_union_null hIio hIoi)
  -- Step 3: Power-series coefficient matching, integration by parts, and circle inversion
  have hR₁_inv_lt : R₁⁻¹ < ε₀ := by
    rw [← inv_inv ε₀]; exact inv_strictAnti₀ hR₀_pos (by dsimp [R₁, R₀]; linarith)
  set d_nev : ℕ → ℂ := fun m ↦ match m with
    | 0 => (b_lin : ℂ)
    | 1 => ((S_plus Complex.I).re : ℂ) - ∫ x in Set.Icc (-R₁) R₁, (x : ℂ) ∂rho
    | j + 2 => -(∫ x in Set.Icc (-R₁) R₁, (x : ℂ) ^ j * (1 + (x : ℂ) ^ 2) ∂rho)
  set ψ₁ : ℂ → ℂ := fun s ↦
    (b_lin : ℂ) + (((S_plus Complex.I).re : ℂ) - ∫ x in Set.Icc (-R₁) R₁, (x : ℂ) ∂rho) * s -
      ∫ x in Set.Icc (-R₁) R₁, s ^ 2 * (1 + (x : ℂ) ^ 2) / (1 - s * (x : ℂ)) ∂rho
  have hψ₁_sum : ∀ s ∈ Metric.ball (0 : ℂ) R₁⁻¹, HasSum (fun m : ℕ ↦ s ^ m * d_nev m) (ψ₁ s) :=
    hasSum_nevanlinna_tail hR₁_pos b_lin (S_plus Complex.I).re
  have hφ₁_eq_ψ₁ : Set.EqOn φ₁ ψ₁ (Metric.ball (0 : ℂ) R₁⁻¹) := by
    have hagree_lo : ∀ s ∈ Metric.ball (0 : ℂ) R₁⁻¹, s.im < 0 → φ₁ s = ψ₁ s := fun s hs hsim ↦ by
      have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hsim; linarith
      have hs_lt : ‖s‖ < R₁⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hs
      have hsx_ne : ∀ x ∈ Set.Icc (-R₁) R₁, (1 : ℂ) - s * (x : ℂ) ≠ 0 := fun x hx h0 ↦ by
        have h1 : ‖s * (x : ℂ)‖ < 1 := calc
          ‖s * (x : ℂ)‖ = ‖s‖ * |x| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖s‖ * R₁ := mul_le_mul_of_nonneg_left (abs_le.mpr hx) (norm_nonneg s)
          _ < R₁⁻¹ * R₁ := mul_lt_mul_of_pos_right hs_lt hR₁_pos
          _ = 1 := inv_mul_cancel₀ hR₁_pos.ne'
        rw [(sub_eq_zero.mp h0).symm, norm_one] at h1; linarith
      have hsinv_im : 0 < s⁻¹.im := by
        rw [Complex.inv_im]; exact div_pos (neg_pos.mpr hsim) (Complex.normSq_pos.mpr hs_ne)
      have hsinv_norm : R₀ < ‖s⁻¹‖ := by
        have h1 : R₁ < ‖s⁻¹‖ := by
          rw [norm_inv]; exact (lt_inv_comm₀ hR₁_pos (norm_pos_iff.mpr hs_ne)).mpr hs_lt
        linarith
      have hS_s : S_plus s⁻¹ = s⁻¹ * φ₁ s := by
        simpa [S_tilde] using hS_eq_ext ⟨hsinv_im, hsinv_norm⟩
      have hset_int : (∫ x, s * TauCeti.nevanlinnaKernel s⁻¹ x ∂rho) =
          ∫ x in Set.Icc (-R₁) R₁, s * TauCeti.nevanlinnaKernel s⁻¹ x ∂rho := by
        rw [← MeasureTheory.integral_add_compl measurableSet_Icc]
        · rw [MeasureTheory.setIntegral_measure_zero _ hrho_compl, add_zero]
        · exact (TauCeti.integrable_nevanlinnaKernel hsinv_im rho).const_mul s
      rw [show φ₁ s = s * S_plus s⁻¹ by rw [hS_s, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul],
        hrep s⁻¹ hsinv_im, mul_add, mul_add, ← mul_assoc, mul_comm s (b_lin : ℂ), mul_assoc,
        mul_inv_cancel₀ hs_ne, mul_one, ← MeasureTheory.integral_const_mul, hset_int]
      have hkern : ∀ x ∈ Set.Icc (-R₁) R₁,
          s * TauCeti.nevanlinnaKernel s⁻¹ x =
            -(s * (x : ℂ)) - s ^ 2 * (1 + (x : ℂ) ^ 2) / (1 - s * (x : ℂ)) := fun x hx ↦ by
        have hnum : (x : ℂ) - s⁻¹ = -(1 - s * (x : ℂ)) / s := by field_simp [hs_ne]; ring
        rw [TauCeti.nevanlinnaKernel_def, hnum]; field_simp [hs_ne, hsx_ne x hx]; ring
      have hint1 : IntegrableOn (fun x : ℝ ↦ -(s * (x : ℂ))) (Set.Icc (-R₁) R₁) rho :=
        (by fun_prop : Continuous fun x : ℝ ↦ -(s * (x : ℂ))).continuousOn.integrableOn_compact
          isCompact_Icc
      have hint2 : IntegrableOn (fun x : ℝ ↦ s ^ 2 * (1 + (x : ℂ) ^ 2) / (1 - s * (x : ℂ)))
          (Set.Icc (-R₁) R₁) rho :=
        ContinuousOn.integrableOn_compact isCompact_Icc
          (ContinuousOn.div (by fun_prop) (by fun_prop) hsx_ne)
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hkern,
        MeasureTheory.integral_sub hint1 hint2, MeasureTheory.integral_neg,
        MeasureTheory.integral_const_mul]
      dsimp [ψ₁]; ring
    set s₀ : ℂ := -Complex.I * ((R₁⁻¹ / 2 : ℝ) : ℂ)
    have hs₀_mem : s₀ ∈ Metric.ball (0 : ℂ) R₁⁻¹ := by
      rw [Metric.mem_ball, dist_zero_right]
      simp only [s₀, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ R₁⁻¹ / 2)]
      linarith [inv_pos.mpr hR₁_pos]
    have hev : φ₁ =ᶠ[𝓝 s₀] ψ₁ := Filter.eventuallyEq_of_mem
      ((Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds
        ⟨hs₀_mem, by simp [s₀]; linarith [inv_pos.mpr hR₁_pos]⟩)
      fun s hs ↦ hagree_lo s hs.1 hs.2
    exact (hφ₁_ana.mono (Metric.ball_subset_ball
      hR₁_inv_lt.le)).eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_of_hasSum_ball (inv_pos.mpr hR₁_pos) hψ₁_sum)
      (convex_ball (0 : ℂ) R₁⁻¹).isPreconnected hs₀_mem
      (hev.filter_mono nhdsWithin_le_nhds).frequently
  -- Match `2k`-th Taylor coefficient, integrate by parts, and invert `C(c₁, r₁)` to `C(c₀, r₀)`
  have hcoeff :
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ α in C((c₁ : ℂ), r₁), α *
          ((((α • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹ * (-(Y * X⁻¹))) ^ (2 * k) *
            (α • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹).trace)) = d_nev (2 * k) :=
    eq_coeff_of_hasSum_ball (inv_pos.mpr hR₁_pos)
      (fun s hs ↦ hφ₁_sum' s (Metric.ball_subset_ball hR₁_inv_lt.le hs))
      (fun s hs ↦ by rw [hφ₁_eq_ψ₁ hs]; exact hψ₁_sum s hs) (2 * k)
  have hcoeff_ibp : ((2 * k : ℕ) : ℂ) * d_nev (2 * k) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ α in C((c₁ : ℂ), r₁),
          (((α • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹ * (-(Y * X⁻¹))) ^ (2 * k)).trace := by
    have hibp := circleIntegral_pow_mul_trace_resolvent_ibp X⁻¹ (-(Y * X⁻¹)) hr₁ hXinv_avoid
      (p := 1) (m := 2 * k)
    rw [← hcoeff]
    calc ((2 * k : ℕ) : ℂ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ α in C((c₁ : ℂ), r₁), α *
            ((((α • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹ * (-(Y * X⁻¹))) ^ (2 * k) *
              (α • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹).trace))
        = (2 * Real.pi * Complex.I : ℂ)⁻¹ * (((2 * k : ℕ) : ℂ) *
            ∮ α in C((c₁ : ℂ), r₁), α ^ 1 *
              ((((α • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹ * (-(Y * X⁻¹))) ^ (2 * k) *
                (α • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹).trace)) := by simp only [pow_one]; ring
      _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ * ((1 : ℕ) * ∮ α in C((c₁ : ℂ), r₁), α ^ 0 *
            ((((α • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹ * (-(Y * X⁻¹))) ^ (2 * k)).trace)) := by rw [hibp]
      _ = _ := by simp
  have hcontR1 : ContinuousOn (fun α : ℂ ↦ (α • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹)
      (Metric.sphere (c₁ : ℂ) r₁) :=
    fun α hα ↦ (continuousAt_inv_smul_sub X⁻¹ (hXinv_avoid α hα)).continuousWithinAt
  have hinv_ci : (∮ α in C((c₁ : ℂ), r₁),
      (((α • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹ * (-(Y * X⁻¹))) ^ (2 * k)).trace) =
      -(∮ z in C((c₀ : ℂ), r₀),
        (((z⁻¹ • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹ * (-(Y * X⁻¹))) ^ (2 * k)).trace * (z⁻¹) ^ 2) :=
    circleIntegral_inv_eq_neg_circleIntegral hr₀ hpos
      ((LinearMap.continuous_of_finiteDimensional (Matrix.traceLinearMap ι ℂ ℂ)).comp_continuousOn
        ((hcontR1.mul continuousOn_const).pow (2 * k)))
  have hcongr_inv : EqOn
      (fun z : ℂ ↦
        (((z⁻¹ • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹ * (-(Y * X⁻¹))) ^ (2 * k)).trace * (z⁻¹) ^ 2)
      (fun z : ℂ ↦ z ^ (2 * k - 2) * (((z • (1 : Matrix ι ι ℂ) - X)⁻¹ * Y) ^ (2 * k)).trace)
      (Metric.sphere (c₀ : ℂ) r₀) := fun z hz ↦ by
    dsimp only
    have hz_re : 0 < z.re := by
      have hre : |z.re - c₀| ≤ r₀ := by
        have hnorm : ‖z - (c₀ : ℂ)‖ = r₀ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        simpa [Complex.sub_re, Complex.ofReal_re, hnorm] using Complex.abs_re_le_norm (z - (c₀ : ℂ))
      linarith [(abs_le.mp hre).1]
    have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_re; linarith
    have hz_avoid : IsUnit (z • (1 : Matrix ι ι ℂ) - X).det :=
      (notMem_charpoly_roots_iff_isUnit_det _ _).mp fun hmem ↦ by
        rw [IsHermitian.charpoly_roots_eq_map_eigenvalues hX] at hmem
        rcases Multiset.mem_map.mp hmem with ⟨i, _, hi⟩
        have hball := heigs i (by linarith [show z.re = hX.eigenvalues i by rw [← hi]; simp])
        rw [hi] at hball
        exact (ne_of_lt (Metric.mem_ball.mp hball)) (Metric.mem_sphere.mp hz)
    have hcomm : X * (z • (1 : Matrix ι ι ℂ) - X)⁻¹ = (z • (1 : Matrix ι ι ℂ) - X)⁻¹ * X := by
      have h1 : (z • (1 : Matrix ι ι ℂ) - X) * X = X * (z • (1 : Matrix ι ι ℂ) - X) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one]
      calc X * (z • (1 : Matrix ι ι ℂ) - X)⁻¹
          = (z • (1 : Matrix ι ι ℂ) - X)⁻¹ * ((z • (1 : Matrix ι ι ℂ) - X) * X) *
              (z • (1 : Matrix ι ι ℂ) - X)⁻¹ := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hz_avoid, Matrix.one_mul]
        _ = (z • (1 : Matrix ι ι ℂ) - X)⁻¹ * X := by
              rw [h1]
              simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hz_avoid, Matrix.mul_one]
    have hres_inv : (z⁻¹ • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹ =
        (-z) • (X * (z • (1 : Matrix ι ι ℂ) - X)⁻¹) := by
      refine Matrix.inv_eq_left_inv ?_
      have hterm2 : X * (z • (1 : Matrix ι ι ℂ) - X)⁻¹ * X⁻¹ = (z • (1 : Matrix ι ι ℂ) - X)⁻¹ := by
        rw [hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv X hXdet, Matrix.mul_one]
      calc (-z) • (X * (z • (1 : Matrix ι ι ℂ) - X)⁻¹) * (z⁻¹ • (1 : Matrix ι ι ℂ) - X⁻¹)
          = (-z) • (z⁻¹ • (X * (z • (1 : Matrix ι ι ℂ) - X)⁻¹) -
              X * (z • (1 : Matrix ι ι ℂ) - X)⁻¹ * X⁻¹) := by
            rw [Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
        _ = (-z) • (z⁻¹ • (X * (z • (1 : Matrix ι ι ℂ) - X)⁻¹) -
              (z • (1 : Matrix ι ι ℂ) - X)⁻¹) := by
            rw [hterm2]
        _ = (z • (1 : Matrix ι ι ℂ) - X) * (z • (1 : Matrix ι ι ℂ) - X)⁻¹ := by
            rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hz_ne, neg_one_smul, neg_smul,
              sub_neg_eq_add, add_comm, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
            abel
        _ = 1 := Matrix.mul_nonsing_inv _ hz_avoid
    have hpow_conj : ∀ m : ℕ, (X * ((z • (1 : Matrix ι ι ℂ) - X)⁻¹ * Y) * X⁻¹) ^ m =
        X * ((z • (1 : Matrix ι ι ℂ) - X)⁻¹ * Y) ^ m * X⁻¹ := fun m ↦ by
      induction m with
      | zero => simp [Matrix.mul_nonsing_inv X hXdet]
      | succ m ih =>
        rw [pow_succ, pow_succ, ih]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc X⁻¹ X, Matrix.nonsing_inv_mul X hXdet, Matrix.one_mul]
    rw [show (z⁻¹ • (1 : Matrix ι ι ℂ) - X⁻¹)⁻¹ * (-(Y * X⁻¹)) =
        z • (X * ((z • (1 : Matrix ι ι ℂ) - X)⁻¹ * Y) * X⁻¹) by
        rw [hres_inv, Matrix.smul_mul, Matrix.mul_neg, neg_smul, smul_neg, neg_neg]
        simp only [Matrix.mul_assoc],
      smul_pow, hpow_conj (2 * k), Matrix.trace_smul, Matrix.trace_mul_cycle,
      Matrix.nonsing_inv_mul X hXdet, Matrix.one_mul, smul_eq_mul]
    have hz_pow : z ^ (2 * k) * (z⁻¹) ^ 2 = z ^ (2 * k - 2) := by
      conv_lhs => rw [show 2 * k = (2 * k - 2) + 2 by omega, pow_add]
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz_ne, one_pow, mul_one]
    rw [mul_right_comm, hz_pow]
  have hfinal_eq :
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C((c₀ : ℂ), r₀),
          z ^ (2 * k - 2) * (((z • (1 : Matrix ι ι ℂ) - X)⁻¹ * Y) ^ (2 * k)).trace =
      ((2 * k : ℕ) : ℂ) *
        (∫ x in Set.Icc (-R₁) R₁, (x : ℂ) ^ (2 * k - 2) * (1 + (x : ℂ) ^ 2) ∂rho) := by
    have hd_val : d_nev (2 * k) =
        -(∫ x in Set.Icc (-R₁) R₁, (x : ℂ) ^ (2 * k - 2) * (1 + (x : ℂ) ^ 2) ∂rho) := by
      rw [show 2 * k = (2 * k - 2) + 2 by omega]; rfl
    rw [hd_val, hinv_ci, circleIntegral.integral_congr hr₀.le hcongr_inv, mul_neg, mul_neg]
      at hcoeff_ibp
    exact (neg_inj.mp hcoeff_ibp).symm
  rw [hfinal_eq, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
      ((by fun_prop : Continuous fun x : ℝ ↦
        (x : ℂ) ^ (2 * k - 2) * (1 + (x : ℂ) ^ 2)).continuousOn.integrableOn_compact isCompact_Icc)]
  refine mul_nonneg (Nat.cast_nonneg _) (MeasureTheory.setIntegral_nonneg measurableSet_Icc
    fun x _ ↦ ?_)
  have hre : ((x : ℂ) ^ (2 * k - 2) * (1 + (x : ℂ) ^ 2)).re = x ^ (2 * k - 2) * (1 + x ^ 2) := by
    rw [show (x : ℂ) ^ (2 * k - 2) * (1 + (x : ℂ) ^ 2) =
      ((x ^ (2 * k - 2) * (1 + x ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [Complex.reCLM_apply, hre, show 2 * k - 2 = 2 * (k - 1) by omega, pow_mul]
  positivity

end PaperLib.Matrix

end
