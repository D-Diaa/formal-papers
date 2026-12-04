module

public import PaperLib.Analysis.Fourier.HausdorffYoungLp
public import PaperLib.MeasureTheory.Integral.SharpYoung.OneDim
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import PaperLib.Analysis.BooleanFunction.ComplexHypercontractivity
import PaperLib.Analysis.Fourier.Summability.Convergence
import PaperLib.Analysis.Fourier.Uncertainty.Heisenberg
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Independence.Basic

/-!
# Beckner's Sharp One-Dimensional Hausdorff–Young Inequality

This module proves Beckner's (1975) sharp one-dimensional Hausdorff–Young inequality on `ℝ`:
for `1 < p ≤ 2` and Hölder conjugate exponent `p' = p.conjExponent`, the Fourier transform on
`L^p(ℝ)` satisfies
$$\|\mathcal{F}f\|_{L^{p'}(\mathbb{R})} \le C_p \|f\|_{L^p(\mathbb{R})}, \qquad
  C_p = \left(\frac{p^{1/p}}{(p')^{1/p'}}\right)^{1/2} = \mathrm{becknerYoungConst}(p),$$
with equality achieved by the centered Gaussian $g(x) = e^{-x^2}$.

The proof takes Beckner's Central Limit Theorem limit of dual-exponent complex Boolean
hypercontractivity (`BooleanFunction.cubeLpNormC_complexNoiseOp_beckner_dual_le`) via the
Lyapunov–Lindeberg CLT on `{0, 1}^N`, specializes to purely imaginary parameters to obtain the
sharp bound for Gaussian-damped trigonometric polynomials, and extends via periodic Cesàro–Fejér
approximation on `AddCircle (2 * L)` and density of $C_c(\mathbb{R}, \mathbb{C})$ in
$L^p(\mathbb{R})$.

## Main declarations

* `MeasureTheory.norm_fourierTransformLp_real_le_becknerYoungConst`: operator norm bound
  `‖fourierTransformLp ℝ p hp₂‖ ≤ becknerYoungConst p.toReal` for `1 < p ≤ 2`.
* `MeasureTheory.eLpNorm_fourierTransformLp_real_le_becknerYoungConst`: `eLpNorm` bound
  `eLpNorm (fourierTransformLp ℝ p hp₂ f) p.conjExponent volume ≤`
  `ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm f p volume`.
* `MeasureTheory.Integrable.eLpNorm_fourier_real_le_becknerYoungConst`: pointwise Fourier integral
  `eLpNorm` bound for integrable functions `f : ℝ → ℂ`.
* `SchwartzMap.eLpNorm_fourier_real_le_becknerYoungConst`: sharp Hausdorff–Young `eLpNorm` bound
  for Schwartz functions `φ : 𝓢(ℝ, ℂ)`.
* `SchwartzMap.eLpNorm_fourier_gaussian_real_eq_becknerYoungConst`: exact equality on the centered
  Gaussian `SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) zero_lt_one`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped ENNReal NNReal Topology FourierTransform SchwartzMap Real

namespace SharpHausdorffYoungAux

open BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_sq)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" N "]" => (Fin N → Bool)

/-! ### Section 1: Product Functions and Sub-Gaussian Bounds on the Boolean Hypercube -/

private def rademacherSum (N : ℕ) (x : Ω[N]) : ℝ :=
  (Real.sqrt N)⁻¹ * ∑ j : Fin N, σ (x j)

private def cubeProd (N : ℕ) (w : ℂ) (x : Ω[N]) : ℂ :=
  ∏ j : Fin N, (1 + (w / (Real.sqrt N : ℂ)) * (σ (x j) : ℂ))

private def cubeProdReal (N : ℕ) (w : ℂ) (s : ℝ) : ℂ :=
  Complex.exp
    ((((N : ℝ) + Real.sqrt N * s) / 2 : ℝ) * Complex.log (1 + w / (Real.sqrt N : ℂ)) +
      (((N : ℝ) - Real.sqrt N * s) / 2 : ℝ) * Complex.log (1 - w / (Real.sqrt N : ℂ)))

private lemma cubeProd_eq_sum_walshChar (N : ℕ) (w : ℂ) (x : Ω[N]) :
    cubeProd N w x =
      ∑ S : Finset (Fin N), (w / (Real.sqrt N : ℂ)) ^ S.card * (walshChar S x : ℂ) := by
  rw [cubeProd, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, walshChar_def, Complex.ofReal_prod]

private lemma complexNoiseOp_cubeProd (N : ℕ) (z w : ℂ) :
    complexNoiseOp z (cubeProd N w) = cubeProd N (z * w) := by
  ext x
  rw [funext (cubeProd_eq_sum_walshChar N w),
    congr_fun (complexNoiseOp_sum z Finset.univ _) x, cubeProd_eq_sum_walshChar N (z * w) x]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [congr_fun (complexNoiseOp_smul z _ _) x, congr_fun (complexNoiseOp_walshChar z S) x,
    ← mul_assoc, ← mul_pow, div_mul_eq_mul_div, mul_comm w z]

private lemma complexNoiseOp_sum_cubeProd (N M : ℕ) (z : ℂ) (c w : Fin M → ℂ) :
    complexNoiseOp z (fun x : Ω[N] ↦ ∑ m : Fin M, c m * cubeProd N (w m) x) =
      fun x : Ω[N] ↦ ∑ m : Fin M, c m * cubeProd N (z * w m) x := by
  ext x; rw [congr_fun (complexNoiseOp_sum z Finset.univ _) x]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [congr_fun (complexNoiseOp_smul z (c m) (cubeProd N (w m))) x, complexNoiseOp_cubeProd]

private lemma cubeProd_eq_cubeProdReal {N : ℕ} (hN : 0 < N) {w : ℂ} (hw : ‖w‖ < Real.sqrt N)
    (x : Ω[N]) :
    cubeProd N w x = cubeProdReal N w (rademacherSum N x) := by
  let S_pos := Finset.univ.filter (fun j : Fin N ↦ x j = false)
  let S_neg := Finset.univ.filter (fun j : Fin N ↦ ¬ x j = false)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hcard_sum : (S_pos.card : ℝ) + (S_neg.card : ℝ) = (N : ℝ) := by
    simpa [S_pos, S_neg] using Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin N)) (fun j : Fin N ↦ x j = false) (fun _ ↦ (1 : ℝ))
  have hsign_sum : ∑ j : Fin N, σ (x j) = (S_pos.card : ℝ) - (S_neg.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ x j = false),
      (Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2, boolSign_false] :
        ∑ j ∈ S_pos, σ (x j) = ∑ _j ∈ S_pos, (1 : ℝ)),
      (Finset.sum_congr rfl fun j hj ↦ by
        rw [Bool.eq_true_of_ne_false (Finset.mem_filter.mp hj).2, boolSign_true] :
        ∑ j ∈ S_neg, σ (x j) = ∑ _j ∈ S_neg, (-1 : ℝ))]
    simp [sub_eq_add_neg]
  have hsr : Real.sqrt N * rademacherSum N x = (S_pos.card : ℝ) - (S_neg.card : ℝ) := by
    rw [rademacherSum, mul_inv_cancel_left₀ hsqrt_pos.ne', hsign_sum]
  have hu_lt : ‖w / (Real.sqrt N : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
    exact (div_lt_one hsqrt_pos).mpr hw
  have h1_ne : 1 + w / (Real.sqrt N : ℂ) ≠ 0 := fun h0 ↦ by
    have hge : 1 - ‖w / (Real.sqrt N : ℂ)‖ ≤ ‖1 + w / (Real.sqrt N : ℂ)‖ := by
      simpa using norm_sub_norm_le 1 (-(w / (Real.sqrt N : ℂ)))
    rw [h0, norm_zero] at hge; linarith
  have h2_ne : 1 - w / (Real.sqrt N : ℂ) ≠ 0 := fun h0 ↦ by
    have hge : 1 - ‖w / (Real.sqrt N : ℂ)‖ ≤ ‖1 - w / (Real.sqrt N : ℂ)‖ := by
      simpa using norm_sub_norm_le 1 (w / (Real.sqrt N : ℂ))
    rw [h0, norm_zero] at hge; linarith
  rw [cubeProd, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin N ↦ x j = false),
    (Finset.prod_congr rfl fun j hj ↦ by
      rw [(Finset.mem_filter.mp hj).2, boolSign_false, Complex.ofReal_one, mul_one] :
      ∏ j ∈ S_pos, (1 + (w / (Real.sqrt N : ℂ)) * (σ (x j) : ℂ)) =
      ∏ _j ∈ S_pos, (1 + w / (Real.sqrt N : ℂ))),
    (Finset.prod_congr rfl fun j hj ↦ by
      rw [Bool.eq_true_of_ne_false (Finset.mem_filter.mp hj).2, boolSign_true,
        Complex.ofReal_neg, Complex.ofReal_one]; ring :
      ∏ j ∈ S_neg, (1 + (w / (Real.sqrt N : ℂ)) * (σ (x j) : ℂ)) =
      ∏ _j ∈ S_neg, (1 - w / (Real.sqrt N : ℂ))),
    Finset.prod_const, Finset.prod_const, cubeProdReal]
  conv_lhs =>
    rw [← Complex.exp_log h1_ne, ← Complex.exp_log h2_ne, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [← (by linarith : (S_pos.card : ℝ) = ((N : ℝ) + Real.sqrt N * rademacherSum N x) / 2),
    ← (by linarith : (S_neg.card : ℝ) = ((N : ℝ) - Real.sqrt N * rademacherSum N x) / 2)]
  simp only [Complex.ofReal_natCast]

private lemma norm_log_one_add_sub_quadratic_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - (u - u ^ 2 / 2)‖ ≤ (2 / 3) * ‖u‖ ^ 3 := by
  have htay : Complex.logTaylor 3 u = u - u ^ 2 / 2 := by
    simp only [Complex.logTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num; ring
  have hbound := Complex.norm_log_sub_logTaylor_le 2 (hu.trans_lt (by norm_num))
  rw [htay] at hbound; norm_num at hbound
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  calc ‖Complex.log (1 + u) - (u - u ^ 2 / 2)‖
      ≤ ‖u‖ ^ 3 * (1 - ‖u‖)⁻¹ / 3 := hbound
    _ ≤ ‖u‖ ^ 3 * 2 / 3 := by gcongr
    _ = (2 / 3) * ‖u‖ ^ 3 := by ring

private lemma re_w_mul_sub_half_sq_le (w : ℂ) (s : ℝ) :
    (w * (s : ℂ) - w ^ 2 / 2).re ≤ ‖w‖ * |s| + ‖w‖ ^ 2 / 2 := by
  have hre1 : (w * (s : ℂ)).re ≤ ‖w‖ * |s| := by
    calc (w * (s : ℂ)).re ≤ ‖w * (s : ℂ)‖ := Complex.re_le_norm _
      _ = ‖w‖ * |s| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hre2 : -(w ^ 2 / 2).re ≤ ‖w‖ ^ 2 / 2 := by
    have : |(w ^ 2).re| ≤ ‖w‖ ^ 2 := (Complex.abs_re_le_norm (w ^ 2)).trans_eq (norm_pow w 2)
    have hre_half : (w ^ 2 / 2).re = (w ^ 2).re / 2 := by
      rw [div_eq_mul_inv, Complex.mul_re]; norm_num [div_eq_mul_inv]
    linarith [neg_le_of_abs_le this]
  simpa [sub_eq_add_neg] using add_le_add hre1 hre2

private lemma tendstoUniformlyOn_cubeProdReal (w : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun N : ℕ ↦ cubeProdReal N w)
      (fun s : ℝ ↦ Complex.exp (w * (s : ℂ) - w ^ 2 / 2)) atTop (Set.Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let M_exp : ℝ := Real.exp (‖w‖ * R + ‖w‖ ^ 2 / 2)
  have hM_pos : 0 < M_exp := Real.exp_pos _
  have hlim : Tendsto (fun N : ℕ ↦
      (2 / 3) * ‖w‖ ^ 3 * ((Real.sqrt N)⁻¹ + R * (N : ℝ)⁻¹)) atTop (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun N : ℕ ↦ R * (N : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul R
    simpa using (h1.add h2).const_mul ((2 / 3) * ‖w‖ ^ 3)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (4 * ‖w‖ ^ 2))
  have hev1 : ∀ᶠ N : ℕ in atTop,
      (2 / 3) * ‖w‖ ^ 3 * ((Real.sqrt N)⁻¹ + R * (N : ℝ)⁻¹) < min 1 (ε / (2 * M_exp)) :=
    (tendsto_order.mp hlim).2 _ (lt_min one_pos (div_pos hε (by positivity)))
  filter_upwards [eventually_ge_atTop N₀, hev1] with N hN hsmall s hs
  have hN1 : (1 : ℝ) ≤ N := (le_max_left 1 _).trans (hN₀.trans (by exact_mod_cast hN))
  have hNw : 4 * ‖w‖ ^ 2 ≤ N := (le_max_right _ _).trans (hN₀.trans (by exact_mod_cast hN))
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
  set u : ℂ := w / (Real.sqrt N : ℂ)
  have hu_le : ‖u‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
      div_le_div_iff₀ hsqrt_pos two_pos]
    have hsq : (2 * ‖w‖) ^ 2 ≤ (Real.sqrt N) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
    nlinarith [norm_nonneg w]
  have hlog1 := norm_log_one_add_sub_quadratic_le hu_le
  have hlog2 : ‖Complex.log (1 - u) - (-u - u ^ 2 / 2)‖ ≤ (2 / 3) * ‖u‖ ^ 3 := by
    have h := norm_log_one_add_sub_quadratic_le (by simpa using hu_le : ‖-u‖ ≤ 1 / 2)
    rwa [← sub_eq_add_neg, neg_sq, norm_neg] at h
  set a_pos : ℝ := ((N : ℝ) + Real.sqrt N * s) / 2
  set a_neg : ℝ := ((N : ℝ) - Real.sqrt N * s) / 2
  have hs_abs : |s| ≤ R := abs_le.mpr hs
  have ha_sum : |a_pos| + |a_neg| ≤ (N : ℝ) + Real.sqrt N * R := by
    have h1 : |a_pos| ≤ ((N : ℝ) + Real.sqrt N * R) / 2 := by
      dsimp only [a_pos]; rw [abs_le]; constructor <;> nlinarith [abs_le.mp hs_abs, hsqrt_pos]
    have h2 : |a_neg| ≤ ((N : ℝ) + Real.sqrt N * R) / 2 := by
      dsimp only [a_neg]; rw [abs_le]; constructor <;> nlinarith [abs_le.mp hs_abs, hsqrt_pos]
    linarith
  have hmain_alg :
      (a_pos : ℂ) * (u - u ^ 2 / 2) + (a_neg : ℂ) * (-u - u ^ 2 / 2) =
        w * (s : ℂ) - w ^ 2 / 2 := by
    have hsqrt_ne : (Real.sqrt N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    have hsq : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
    dsimp only [a_pos, a_neg, u]; push_cast; field_simp [hsqrt_ne]
    linear_combination (2 * w ^ 2) * hsq
  set Δ : ℂ := ((a_pos : ℂ) * Complex.log (1 + u) + (a_neg : ℂ) * Complex.log (1 - u)) -
    (w * (s : ℂ) - w ^ 2 / 2)
  have hΔ_le : ‖Δ‖ ≤ (2 / 3) * ‖w‖ ^ 3 * ((Real.sqrt N)⁻¹ + R * (N : ℝ)⁻¹) := by
    rw [show Δ = (a_pos : ℂ) * (Complex.log (1 + u) - (u - u ^ 2 / 2)) +
        (a_neg : ℂ) * (Complex.log (1 - u) - (-u - u ^ 2 / 2)) by
      dsimp only [Δ]; rw [← hmain_alg]; ring]
    calc ‖(a_pos : ℂ) * (Complex.log (1 + u) - (u - u ^ 2 / 2)) +
            (a_neg : ℂ) * (Complex.log (1 - u) - (-u - u ^ 2 / 2))‖
        ≤ |a_pos| * ((2 / 3) * ‖u‖ ^ 3) + |a_neg| * ((2 / 3) * ‖u‖ ^ 3) :=
          (norm_add_le _ _).trans (by
            simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using add_le_add
              (mul_le_mul_of_nonneg_left hlog1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hlog2 (abs_nonneg _)))
      _ ≤ ((N : ℝ) + Real.sqrt N * R) * ((2 / 3) * ‖u‖ ^ 3) := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right ha_sum (by positivity)
      _ = (2 / 3) * ‖w‖ ^ 3 * ((Real.sqrt N)⁻¹ + R * (N : ℝ)⁻¹) := by
          have hu_norm : ‖u‖ = ‖w‖ / Real.sqrt N := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
          rw [hu_norm, div_pow, show Real.sqrt N ^ 3 = Real.sqrt N ^ 2 * Real.sqrt N by ring,
            Real.sq_sqrt (by linarith)]
          field_simp [hsqrt_pos.ne', (show (N : ℝ) ≠ 0 by linarith)]
  have hΔ_lt := hΔ_le.trans_lt hsmall
  have hexp0_le : ‖Complex.exp (w * (s : ℂ) - w ^ 2 / 2)‖ ≤ M_exp := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((re_w_mul_sub_half_sq_le w s).trans ?_)
    gcongr
  rw [dist_comm, dist_eq_norm, cubeProdReal,
    show Complex.exp ((a_pos : ℂ) * Complex.log (1 + u) + (a_neg : ℂ) * Complex.log (1 - u)) -
        Complex.exp (w * (s : ℂ) - w ^ 2 / 2) =
      Complex.exp (w * (s : ℂ) - w ^ 2 / 2) * (Complex.exp Δ - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; dsimp only [Δ]; ring, norm_mul]
  calc ‖Complex.exp (w * (s : ℂ) - w ^ 2 / 2)‖ * ‖Complex.exp Δ - 1‖
      ≤ M_exp * (2 * ‖Δ‖) := mul_le_mul hexp0_le
        (Complex.norm_exp_sub_one_le (hΔ_lt.trans_le (min_le_left _ _)).le)
        (norm_nonneg _) hM_pos.le
    _ < M_exp * (2 * (ε / (2 * M_exp))) := mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_left (hΔ_lt.trans_le (min_le_right _ _)) two_pos) hM_pos
    _ = ε := by field_simp [hM_pos.ne']

private lemma norm_cubeProd_le {N : ℕ} (hN : 0 < N) (w : ℂ) (x : Ω[N]) :
    ‖cubeProd N w x‖ ≤ Real.exp (‖w‖ ^ 2 / 2 + ‖w‖ * |rademacherSum N x|) := by
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hfac : ∀ j : Fin N,
      ‖1 + (w / (Real.sqrt N : ℂ)) * (σ (x j) : ℂ)‖ ≤
        Real.exp (w.re * (Real.sqrt N)⁻¹ * σ (x j) + ‖w‖ ^ 2 / (2 * N)) := fun j ↦ by
    set u : ℂ := w / (Real.sqrt N : ℂ); set s : ℝ := σ (x j)
    have hnorm_sq : ‖1 + u * (s : ℂ)‖ ^ 2 = 1 + (2 * u.re * s + ‖u‖ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
        zero_add]
      rw [show (1 + u.re * s) * (1 + u.re * s) + u.im * s * (u.im * s) =
        1 + 2 * u.re * s + (u.re * u.re + u.im * u.im) * s ^ 2 by ring,
        show s ^ 2 = 1 from boolSign_sq (x j), mul_one]; ring
    have h1 : ‖1 + u * (s : ℂ)‖ ≤ Real.exp (u.re * s + ‖u‖ ^ 2 / 2) :=
      le_of_sq_le_sq (by
        rw [hnorm_sq, ← Real.exp_nat_mul, add_comm 1]
        exact (Real.add_one_le_exp _).trans_eq (by congr 1; push_cast; ring)) (Real.exp_pos _).le
    rwa [show u.re = w.re * (Real.sqrt N)⁻¹ by
        dsimp only [u]; rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero],
      show ‖u‖ ^ 2 / 2 = ‖w‖ ^ 2 / (2 * N) by
        dsimp only [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
          div_pow, Real.sq_sqrt (by positivity)]; ring] at h1
  rw [cubeProd, norm_prod]
  calc ∏ j : Fin N, ‖1 + (w / (Real.sqrt N : ℂ)) * (σ (x j) : ℂ)‖
      ≤ ∏ j : Fin N, Real.exp (w.re * (Real.sqrt N)⁻¹ * σ (x j) + ‖w‖ ^ 2 / (2 * N)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ hfac j)
    _ = Real.exp (w.re * rademacherSum N x + ‖w‖ ^ 2 / 2) := by
        rw [← Real.exp_sum]; congr 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, rademacherSum]
        field_simp [(Nat.cast_ne_zero.mpr hN.ne')]
    _ ≤ Real.exp (‖w‖ ^ 2 / 2 + ‖w‖ * |rademacherSum N x|) := Real.exp_le_exp.mpr (by
        have h1 : w.re * rademacherSum N x ≤ |w.re| * |rademacherSum N x| := by
          rw [← abs_mul]; exact le_abs_self _
        linarith [mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm w)
          (abs_nonneg (rademacherSum N x))])

private lemma cubeExpect_prod_fin (N : ℕ) (g : Fin N → Bool → ℝ) :
    cubeExpect (fun x : Ω[N] ↦ ∏ j : Fin N, g j (x j)) =
      ∏ j : Fin N, ((g j false + g j true) / 2) := by
  induction N with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty, cubeExpect_const]
  | succ N ih =>
      let e : Bool × Ω[N] ≃ Ω[N + 1] :=
        { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun x ↦ (x 0, fun k ↦ x k.succ),
          left_inv := fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl),
          right_inv := fun x ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j }
      rw [cubeExpect_def,
        show (@Finset.univ Ω[N + 1] instFintypeBoolCube) = (@Finset.univ Ω[N + 1] Pi.instFintype) by
          ext x; simp,
        ← e.sum_comp (fun x : Ω[N + 1] ↦ ∏ j : Fin (N + 1), g j (x j)), Fintype.sum_prod_type]
      simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, e, Equiv.coe_fn_mk, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      have hpow : (2 : ℝ) ^ Fintype.card (Fin (N + 1)) = 2 * (2 : ℝ) ^ Fintype.card (Fin N) := by
        simp [pow_succ']
      rw [← Finset.mul_sum, ← Finset.mul_sum, hpow, ← add_mul, mul_div_mul_comm,
        add_comm (g 0 true),
        ← show (@Finset.univ Ω[N] instFintypeBoolCube) = (@Finset.univ Ω[N] Pi.instFintype) by
          ext x; simp,
        ← cubeExpect_def, ih]

private lemma cubeExpect_exp_mul_rademacherSum_le {N : ℕ} (hN : 0 < N) (t : ℝ) :
    cubeExpect (fun x : Ω[N] ↦ Real.exp (t * rademacherSum N x)) ≤ Real.exp (t ^ 2 / 2) := by
  rw [show (fun x : Ω[N] ↦ Real.exp (t * rademacherSum N x)) =
      fun x : Ω[N] ↦ ∏ j : Fin N, Real.exp ((t / Real.sqrt N) * σ (x j)) by
      ext x; rw [← Real.exp_sum, rademacherSum, ← Finset.mul_sum]; congr 1; ring,
    cubeExpect_prod_fin N (fun _ b ↦ Real.exp ((t / Real.sqrt N) * σ b))]
  refine (Finset.prod_le_prod₀ (g := fun _ : Fin N ↦ Real.exp (t ^ 2 / (2 * N)))
    (fun _ _ ↦ by positivity) fun _ _ ↦ ?_).trans_eq ?_
  · rw [boolSign_false, boolSign_true, mul_one, mul_neg_one, ← Real.cosh_eq]
    refine (Real.cosh_le_exp_half_sq _).trans_eq ?_
    congr 1; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nsmul, nsmul_eq_mul]
    congr 1; field_simp [(Nat.cast_ne_zero.mpr hN.ne')]

private lemma cubeExpect_tail_exp_le {N : ℕ} (hN : 0 < N) {t : ℝ} (R : ℝ) :
    cubeExpect (fun x : Ω[N] ↦
        if R < |rademacherSum N x| then Real.exp (t * |rademacherSum N x|) else 0) ≤
      Real.exp (-R) * (2 * Real.exp ((t + 1) ^ 2 / 2)) := by
  have habs_exp : cubeExpect (fun x : Ω[N] ↦ Real.exp ((t + 1) * |rademacherSum N x|)) ≤
      2 * Real.exp ((t + 1) ^ 2 / 2) := by
    refine ((cubeExpect_mono fun x ↦ ?_).trans_eq (cubeExpect_add _ _)).trans
      ((add_le_add (cubeExpect_exp_mul_rademacherSum_le hN (t + 1))
        (cubeExpect_exp_mul_rademacherSum_le hN (-(t + 1)))).trans_eq (by rw [neg_sq]; ring))
    rcases le_total 0 (rademacherSum N x) with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-(t + 1)) * rademacherSum N x)]
    · rw [abs_of_nonpos h, mul_neg, neg_mul]; linarith [Real.exp_pos ((t + 1) * rademacherSum N x)]
  refine (((cubeExpect_mono fun x ↦ ?_).trans_eq (cubeExpect_smul _ _)).trans
    (mul_le_mul_of_nonneg_left habs_exp (Real.exp_pos _).le))
  split_ifs with hx
  · rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  · positivity

/-! ### Section 2: Rademacher CLT and Gaussian Hypercontractivity Limit -/

private noncomputable def boolUniformMeasure : Measure Bool :=
  (2 : ENNReal)⁻¹ • (Measure.count : Measure Bool)

private lemma isProbabilityMeasure_boolUniformMeasure :
    IsProbabilityMeasure boolUniformMeasure := ⟨by
  simp only [boolUniformMeasure, smul_apply, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat, smul_eq_mul]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

private lemma uniformCubeMeasure_eq_pi (N : ℕ) :
    uniformCubeMeasure (Fin N) = Measure.pi (fun _ : Fin N ↦ boolUniformMeasure) := by
  have := isProbabilityMeasure_boolUniformMeasure
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [uniformCubeMeasure_singleton, Measure.pi_singleton]
  simp only [boolUniformMeasure, smul_apply, Measure.count_singleton, smul_eq_mul,
    mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]

private lemma tendstoInDistribution_rademacherSum :
    TendstoInDistribution (fun n : ℕ ↦ rademacherSum (n + 1)) atTop (id : ℝ → ℝ)
      (fun n : ℕ ↦ uniformCubeMeasure (Fin (n + 1))) (gaussianReal 0 1) := by
  let Y : (n : ℕ) → ℕ → Ω[n + 1] → ℝ :=
    fun n j x ↦ if h : j < n + 1 then σ (x ⟨j, h⟩) else 0
  have hindep : ∀ n : ℕ,
      iIndepFun ((Finset.range (n + 1)).restrict (Y n)) (uniformCubeMeasure (Fin (n + 1))) := by
    intro n; rw [uniformCubeMeasure_eq_pi (n + 1)]
    have := isProbabilityMeasure_boolUniformMeasure
    let g : (Finset.range (n + 1) : Set ℕ) → Fin (n + 1) := fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩
    have hpre := (iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ boolUniformMeasure)
      (X := fun _ (b : Bool) ↦ σ b) (fun _ ↦ (measurable_of_countable _).aemeasurable)).precomp
      (g := g) (fun i j hij ↦ Subtype.ext (congr_arg Fin.val hij))
    have heq : ((fun j : Fin (n + 1) ↦ fun x : Ω[n + 1] ↦ σ (x j)) ∘ g) =
        (Finset.range (n + 1)).restrict (Y n) := by
      ext i x; simp only [Function.comp_apply, Finset.restrict, Y, g]
      rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_range.mp i.2))]
    change iIndepFun ((fun j : Fin (n + 1) ↦ fun x : Ω[n + 1] ↦ σ (x j)) ∘ g) _ at hpre
    rwa [heq] at hpre
  have hident : ∀ n : ℕ, ∀ j < n + 1,
      IdentDistrib (Y n j) (Y n 0) (uniformCubeMeasure (Fin (n + 1)))
        (uniformCubeMeasure (Fin (n + 1))) := fun n j hj ↦ by
    refine ⟨(measurable_of_countable _).aemeasurable, (measurable_of_countable _).aemeasurable, ?_⟩
    let sw : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 ⟨j, hj⟩
    let e : Ω[n + 1] ≃ Ω[n + 1] :=
      { toFun := fun x i ↦ x (sw i), invFun := fun x i ↦ x (sw i),
        left_inv := fun _ ↦ funext fun _ ↦ by simp [sw],
        right_inv := fun _ ↦ funext fun _ ↦ by simp [sw] }
    have hcomp : Y n j = Y n 0 ∘ e := by
      ext x; simp only [Y, e, sw, Function.comp_apply]
      rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true (Nat.succ_pos n))]
      simp [Equiv.swap_apply_left]
    have hmp : MeasurePreserving e (uniformCubeMeasure (Fin (n + 1)))
        (uniformCubeMeasure (Fin (n + 1))) :=
      ⟨measurable_of_countable e, Measure.ext_of_singleton fun x ↦ by
        rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton x),
          uniformCubeMeasure_singleton,
          show e ⁻¹' {x} = {e.symm x} by ext y; simp [e.eq_symm_apply],
          uniformCubeMeasure_singleton]⟩
    rw [hcomp, ← hmp.map_eq, Measure.map_map (measurable_of_countable _)
      (measurable_of_countable e), show (Y n 0 ∘ e) ∘ e = Y n 0 from by ext x; simp [e, sw],
      hmp.map_eq]
  have hY0 : ∀ n : ℕ, Y n 0 = fun x : Ω[n + 1] ↦ σ (x 0) := fun n ↦
    funext fun x ↦ by simp only [Y]; rw [dite_eq_left_of_eq_true (eq_true (Nat.succ_pos n))]; rfl
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub_of_lyapunov
    (m := fun n ↦ n + 1) (μ := fun _ ↦ 0) (v := fun _ ↦ 1) (δ := 1)
    (fun _ ↦ Nat.le_add_left 1 _) zero_lt_one hindep hident
    (fun n ↦ by
      rw [hY0 n, integral_uniformCubeMeasure_eq_cubeExpect,
        show (fun x : Ω[n + 1] ↦ σ (x 0)) = walshChar ({0} : Finset (Fin (n + 1))) from
          funext fun x ↦ (walshChar_singleton 0 x).symm, cubeExpect_walshChar]; simp)
    (fun n ↦ by
      simp only [sub_zero]; rw [hY0 n, integral_uniformCubeMeasure_eq_cubeExpect]
      simp only [boolSign_sq, cubeExpect_const])
    (fun _ ↦ zero_lt_one) (fun _ ↦ Integrable.of_finite)
    (by
      have hint_eq : ∀ n : ℕ,
          ∫ x, |Y n 0 x - 0| ^ (2 + (1 : ℝ)) ∂uniformCubeMeasure (Fin (n + 1)) = 1 := fun n ↦ by
        simp only [sub_zero]; rw [hY0 n, integral_uniformCubeMeasure_eq_cubeExpect]
        have h1 : ∀ x : Ω[n + 1], |σ (x 0)| ^ (2 + (1 : ℝ)) = 1 := fun x ↦ by
          rcases CommunicationComplexity.boolSign_eq_one_or_neg_one (x 0) with h | h <;> simp [h]
        simp_rw [h1, cubeExpect_const]
      simp_rw [hint_eq, Real.one_rpow, mul_one]
      exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
        fun n ↦ by simp [neg_div])
    ⟨aemeasurable_id, Measure.map_id⟩
  rwa [show (fun n (x : Ω[n + 1]) ↦
        (√(((n + 1 : ℕ) : ℝ) * 1))⁻¹ * ∑ j ∈ Finset.range (n + 1), (Y n j x - 0)) =
      fun n ↦ rademacherSum (n + 1) by
    ext n x; simp only [mul_one, sub_zero, rademacherSum]; congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Y]; rw [dite_eq_left_of_eq_true (eq_true j.isLt)]] at hclt

private lemma integrable_exp_mul_abs_gaussianReal {t : ℝ} :
    Integrable (fun s : ℝ ↦ Real.exp (t * |s|)) (gaussianReal 0 1) := by
  refine ((by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t :
      Integrable (fun s : ℝ ↦ Real.exp (t * s)) (gaussianReal 0 1)).add
    (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-t))).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable)
    (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; simp only [Pi.add_apply]
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]; linarith [Real.exp_pos (-(t * s))]
  · rw [abs_of_nonpos hs, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * s)]

private lemma norm_sum_rpow_le_of_exp_bound {r : ℝ} (hr : 0 < r) (M : ℕ) (c u : Fin M → ℂ)
    (z : Fin M → ℂ) (t : ℝ)
    (hz : ∀ m : Fin M, ‖z m‖ ≤ Real.exp (‖u m‖ ^ 2 / 2 + ‖u m‖ * |t|)) :
    ‖∑ m : Fin M, c m * z m‖ ^ r ≤
      (∑ m : Fin M, ‖c m‖ * Real.exp (‖u m‖ ^ 2 / 2)) ^ r *
        Real.exp ((r * ∑ m : Fin M, ‖u m‖) * |t|) := by
  let C₀ : ℝ := ∑ m : Fin M, ‖c m‖ * Real.exp (‖u m‖ ^ 2 / 2)
  let W : ℝ := ∑ m : Fin M, ‖u m‖
  have hnorm : ‖∑ m : Fin M, c m * z m‖ ≤ C₀ * Real.exp (W * |t|) := by
    calc ‖∑ m : Fin M, c m * z m‖ ≤ ∑ m : Fin M, ‖c m * z m‖ := norm_sum_le _ _
      _ ≤ ∑ m : Fin M, ‖c m‖ * Real.exp (‖u m‖ ^ 2 / 2 + W * |t|) :=
          Finset.sum_le_sum fun m _ ↦ by
            rw [norm_mul]
            exact mul_le_mul (le_refl _) ((hz m).trans (Real.exp_le_exp.mpr (by
              have hm : ‖u m‖ ≤ W :=
                Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ m)
              gcongr))) (norm_nonneg _) (norm_nonneg _)
      _ = C₀ * Real.exp (W * |t|) := by
          dsimp only [C₀]; simp_rw [Real.exp_add, ← mul_assoc, ← Finset.sum_mul]
  exact (Real.rpow_le_rpow (norm_nonneg _) hnorm hr.le).trans_eq (by
    rw [Real.mul_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) (Real.exp_pos _).le,
      ← Real.exp_mul]; congr 2; ring)

private lemma tendstoUniformlyOn_norm_sum_cubeProdReal_rpow {r : ℝ} (hr : 0 < r) (M : ℕ)
    (c u : Fin M → ℂ) {R : ℝ} (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun s : ℝ ↦ ‖∑ m : Fin M, c m * cubeProdReal N (u m) s‖ ^ r)
      (fun s : ℝ ↦ ‖∑ m : Fin M, c m * Complex.exp (u m * (s : ℂ) - u m ^ 2 / 2)‖ ^ r)
      atTop (Set.Icc (-R) R) := by
  let S_lim : ℝ → ℂ := fun s ↦ ∑ m : Fin M, c m * Complex.exp (u m * (s : ℂ) - u m ^ 2 / 2)
  let S_N : ℕ → ℝ → ℂ := fun N s ↦ ∑ m : Fin M, c m * cubeProdReal N (u m) s
  obtain ⟨B_lim, hB_lim⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (by dsimp only [S_lim]; fun_prop : Continuous S_lim).continuousOn
  have hunif_S : TendstoUniformlyOn S_N S_lim atTop (Set.Icc (-R) R) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
    rcases eq_zero_or_pos M with rfl | hM
    · exact Eventually.of_forall fun N s _ ↦ by simpa [S_N, S_lim] using hδ
    · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      filter_upwards [eventually_all.mpr (fun m : Fin M ↦ Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_cubeProdReal (u m) hR)
        (δ / ((M : ℝ) * (‖c m‖ + 1))) (div_pos hδ (by positivity)))] with N hN s hs
      rw [dist_comm, dist_eq_norm, ← Finset.sum_sub_distrib]
      calc ‖∑ m : Fin M, (c m * cubeProdReal N (u m) s -
              c m * Complex.exp (u m * (s : ℂ) - u m ^ 2 / 2))‖
          ≤ ∑ m : Fin M, ‖c m * cubeProdReal N (u m) s -
              c m * Complex.exp (u m * (s : ℂ) - u m ^ 2 / 2)‖ := norm_sum_le _ _
        _ < ∑ _m : Fin M, δ / M := Finset.sum_lt_sum_of_nonempty
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) fun m _ ↦ by
              rw [← mul_sub, norm_mul]
              have hm := hN m s hs; rw [dist_comm, dist_eq_norm] at hm
              exact ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                (norm_nonneg _)).trans_lt
                (mul_lt_mul_of_pos_left hm (by positivity))).trans_eq
                (by field_simp [hM_pos.ne', (show ‖c m‖ + 1 ≠ 0 by positivity)])
        _ = δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hM_pos.ne']
  rw [Metric.tendstoUniformlyOn_iff] at hunif_S ⊢; intro δ hδ
  obtain ⟨η, hη, hη_dist⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := 0) (b := B_lim + 1)).uniformContinuousOn_of_continuous
      (Real.continuous_rpow_const hr.le).continuousOn) δ hδ
  filter_upwards [hunif_S (min 1 η) (lt_min one_pos hη)] with N hN s hs
  have hsn := hN s hs; rw [dist_comm, dist_eq_norm] at hsn
  refine hη_dist ‖S_lim s‖ ⟨norm_nonneg _, (hB_lim s hs).trans (by linarith)⟩ ‖S_N N s‖
    ⟨norm_nonneg _, (norm_le_insert' _ _).trans
      (add_le_add (hB_lim s hs) (hsn.le.trans (min_le_left _ _)))⟩ ?_
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_norm_sub_norm_le _ _).trans_lt (hsn.trans_le (min_le_right _ _))

private lemma tendsto_cubeExpect_norm_sum_cubeProd_rpow {r : ℝ} (hr : 0 < r) (M : ℕ)
    (c u : Fin M → ℂ) :
    Tendsto (fun n : ℕ ↦
        cubeExpect (fun x : Ω[n + 1] ↦ ‖∑ m : Fin M, c m * cubeProd (n + 1) (u m) x‖ ^ r))
      atTop
      (𝓝 (∫ s : ℝ, ‖∑ m : Fin M, c m * Complex.exp (u m * (s : ℂ) - u m ^ 2 / 2)‖ ^ r
        ∂gaussianReal 0 1)) := by
  let S_lim : ℝ → ℂ := fun s ↦ ∑ m : Fin M, c m * Complex.exp (u m * (s : ℂ) - u m ^ 2 / 2)
  let Φ : ℝ → ℝ := fun s ↦ ‖S_lim s‖ ^ r
  let Φ_N : ℕ → ℝ → ℝ := fun N s ↦ ‖∑ m : Fin M, c m * cubeProdReal N (u m) s‖ ^ r
  let C₀ : ℝ := ∑ m : Fin M, ‖c m‖ * Real.exp (‖u m‖ ^ 2 / 2)
  let W : ℝ := ∑ m : Fin M, ‖u m‖
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS_lim_cont : Continuous S_lim := by dsimp only [S_lim]; fun_prop
  have hΦ_cont : Continuous Φ := (continuous_norm.comp hS_lim_cont).rpow_const fun _ ↦ Or.inr hr.le
  have h_env_N : ∀ (N : ℕ) (hN : 0 < N) (x : Ω[N]),
      ‖∑ m : Fin M, c m * cubeProd N (u m) x‖ ^ r ≤
        C₀ ^ r * Real.exp ((r * W) * |rademacherSum N x|) := fun N hN x ↦
    norm_sum_rpow_le_of_exp_bound hr M c u _ (rademacherSum N x) fun m ↦ norm_cubeProd_le hN (u m) x
  have h_env_lim : ∀ s : ℝ, Φ s ≤ C₀ ^ r * Real.exp ((r * W) * |s|) := fun s ↦
    norm_sum_rpow_le_of_exp_bound hr M c u _ s fun m ↦ by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr
        ((re_w_mul_sub_half_sq_le (u m) s).trans_eq (add_comm _ _))
  have h_env_int : Integrable (fun s : ℝ ↦ C₀ ^ r * Real.exp ((r * W) * |s|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs_gaussianReal.const_mul _
  have h_tail_lim : Tendsto (fun k : ℕ ↦
      ∫ s : ℝ, (1 - max 0 (min 1 ((k : ℝ) + 1 - |s|))) * Φ s ∂gaussianReal 0 1) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence
      (F := fun k s ↦ (1 - max 0 (min 1 ((k : ℝ) + 1 - |s|))) * Φ s) (f := fun _ : ℝ ↦ 0)
      (fun s : ℝ ↦ C₀ ^ r * Real.exp ((r * W) * |s|))
      (fun _ : ℕ ↦ ((continuous_const.sub (continuous_const.max
        (continuous_const.min
          (continuous_const.sub continuous_abs)))).mul hΦ_cont).aestronglyMeasurable)
      h_env_int (fun k : ℕ ↦ ae_of_all _ fun s ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr
          (max_le zero_le_one (min_le_left _ _))) (Real.rpow_nonneg (norm_nonneg _) _))]
        exact (mul_le_mul_of_nonneg_right
          (by linarith [le_max_left (0 : ℝ) (min 1 ((k : ℝ) + 1 - |s|))])
          (Real.rpow_nonneg (norm_nonneg _) _)).trans ((one_mul _).trans_le (h_env_lim s)))
      (ae_of_all _ fun s ↦ by
        obtain ⟨K₀, hK₀⟩ := exists_nat_ge |s|
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop K₀] with k hk
        rw [min_eq_left (by have : |s| ≤ (k : ℝ) := hK₀.trans (by exact_mod_cast hk); linarith),
          max_eq_right zero_le_one, sub_self, zero_mul])
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK1, hK2⟩ := (((tendsto_order.mp (by
      simpa using (((Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).mul_const
        (2 * Real.exp ((r * W + 1) ^ 2 / 2))).const_mul (C₀ ^ r)))).2 (ε / 4) (by positivity)).and
    ((tendsto_order.mp h_tail_lim).2 (ε / 4) (by positivity))).exists
  let R : ℝ := (K : ℝ)
  let χ : ℝ → ℝ := fun s ↦ max 0 (min 1 (R + 1 - |s|))
  have hχ_cont : Continuous χ := by dsimp only [χ]; fun_prop
  have hχ_bounds : ∀ s : ℝ, 0 ≤ χ s ∧ χ s ≤ 1 := fun s ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_one : ∀ s : ℝ, |s| ≤ R → χ s = 1 := fun s hs ↦ by
    dsimp only [χ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ_zero : ∀ s : ℝ, R + 1 ≤ |s| → χ s = 0 := fun s hs ↦ by
    dsimp only [χ]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  obtain ⟨M_Φ, hM_Φ⟩ := (isCompact_Icc (a := -(R + 1)) (b := R + 1)).exists_bound_of_continuousOn
    hΦ_cont.continuousOn
  have hg_bdd : ∀ s : ℝ, ‖χ s * Φ s‖ ≤ max M_Φ 0 := fun s ↦ by
    by_cases hs : |s| ≤ R + 1
    · rw [Real.norm_of_nonneg (mul_nonneg (hχ_bounds s).1 (Real.rpow_nonneg (norm_nonneg _) _))]
      exact ((mul_le_mul_of_nonneg_right (hχ_bounds s).2
        (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq (one_mul _)).trans
        (((le_abs_self (Φ s)).trans (by simpa [Real.norm_eq_abs] using hM_Φ s (abs_le.mp hs))).trans
          (le_max_left _ _))
    · push Not at hs; rw [hχ_zero s hs.le, zero_mul, norm_zero]; exact le_max_right _ _
  let g_R : ℝ →ᵇ ℝ := ⟨ContinuousMap.mk (fun s ↦ χ s * Φ s) (hχ_cont.mul hΦ_cont),
    ⟨2 * max M_Φ 0, fun x y ↦ (dist_le_norm_add_norm _ _).trans (by
      linarith [hg_bdd x, hg_bdd y])⟩⟩
  have hunif_ev : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (-(R + 1)) (R + 1),
      dist (Φ s) (Φ_N N s) < ε / 8 :=
    Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_norm_sum_cubeProdReal_rpow hr M c u (by dsimp only [R]; positivity))
      (ε / 8) (by positivity)
  have hweak_ev : ∀ᶠ n : ℕ in atTop,
      dist (∫ x : Ω[n + 1], g_R (rademacherSum (n + 1) x) ∂uniformCubeMeasure (Fin (n + 1)))
        (∫ s : ℝ, g_R (id s) ∂gaussianReal 0 1) < ε / 4 :=
    Metric.tendsto_nhds.mp ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (measurable_of_countable _).aemeasurable) aemeasurable_id).mp
      tendstoInDistribution_rademacherSum g_R) (ε / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (Finset.univ.sup (fun m : Fin M ↦ ⌈‖u m‖ ^ 2⌉₊ + 1))
  filter_upwards [eventually_ge_atTop N₁, (tendsto_add_atTop_nat 1).eventually hunif_ev, hweak_ev]
    with n hn hunif hw
  have hprod_eq : ∀ x : Ω[n + 1],
      ‖∑ m : Fin M, c m * cubeProd (n + 1) (u m) x‖ ^ r = Φ_N (n + 1) (rademacherSum (n + 1) x) :=
    fun x ↦ by
      dsimp only [Φ_N]; congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1
      refine cubeProd_eq_cubeProdReal (Nat.succ_pos n) ?_ x
      have hm_nat : ⌈‖u m‖ ^ 2⌉₊ + 1 ≤ n + 1 :=
        (Finset.le_sup (f := fun m : Fin M ↦ ⌈‖u m‖ ^ 2⌉₊ + 1) (Finset.mem_univ m)).trans
          (hN₁.trans (hn.trans (Nat.le_add_right n 1)))
      have hm1 : (⌈‖u m‖ ^ 2⌉₊ : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hm_nat
      rw [← Real.sqrt_sq (norm_nonneg (u m))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [Nat.le_ceil (‖u m‖ ^ 2)])
  have hterm1 : |cubeExpect (fun x : Ω[n + 1] ↦ ‖∑ m : Fin M, c m * cubeProd (n + 1) (u m) x‖ ^ r) -
        cubeExpect (fun x : Ω[n + 1] ↦
          χ (rademacherSum (n + 1) x) * ‖∑ m : Fin M, c m * cubeProd (n + 1) (u m) x‖ ^ r)| <
      ε / 4 := by
    rw [← cubeExpect_sub, abs_of_nonneg (cubeExpect_nonneg fun x ↦ by
      have := hχ_bounds (rademacherSum (n + 1) x)
      nlinarith [Real.rpow_nonneg (norm_nonneg (∑ m : Fin M, c m * cubeProd (n + 1) (u m) x)) r])]
    refine ((cubeExpect_mono fun x ↦ ?_).trans_eq (cubeExpect_smul _ _)).trans_lt
      ((mul_le_mul_of_nonneg_left (cubeExpect_tail_exp_le (Nat.add_pos_right n zero_lt_one) (K : ℝ))
        (Real.rpow_nonneg hC₀_nn r)).trans_lt hK1)
    rw [show ‖∑ m : Fin M, c m * cubeProd (n + 1) (u m) x‖ ^ r -
          χ (rademacherSum (n + 1) x) * ‖∑ m : Fin M, c m * cubeProd (n + 1) (u m) x‖ ^ r =
        (1 - χ (rademacherSum (n + 1) x)) *
          ‖∑ m : Fin M, c m * cubeProd (n + 1) (u m) x‖ ^ r by ring]
    by_cases hx : (K : ℝ) < |rademacherSum (n + 1) x|
    · split_ifs with hx'
      · exact (mul_le_mul (by linarith [(hχ_bounds (rademacherSum (n + 1) x)).1])
          (h_env_N (n + 1) (Nat.add_pos_right n zero_lt_one) x)
          (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one).trans_eq (one_mul _)
      · exact absurd hx hx'
    · push Not at hx
      split_ifs with hx'
      · exact absurd hx' (not_lt.mpr hx)
      · rw [hχ_one _ (hx.trans (by dsimp only [R]; linarith)), sub_self, zero_mul, mul_zero]
  have hterm2 : |cubeExpect (fun x : Ω[n + 1] ↦
          χ (rademacherSum (n + 1) x) * ‖∑ m : Fin M, c m * cubeProd (n + 1) (u m) x‖ ^ r) -
        cubeExpect (fun x : Ω[n + 1] ↦
          χ (rademacherSum (n + 1) x) * Φ (rademacherSum (n + 1) x))| < ε / 4 := by
    simp_rw [hprod_eq]; rw [← cubeExpect_sub]
    calc |cubeExpect (fun x : Ω[n + 1] ↦
            χ (rademacherSum (n + 1) x) * Φ_N (n + 1) (rademacherSum (n + 1) x) -
              χ (rademacherSum (n + 1) x) * Φ (rademacherSum (n + 1) x))|
        ≤ cubeExpect (fun x : Ω[n + 1] ↦
            |χ (rademacherSum (n + 1) x) * Φ_N (n + 1) (rademacherSum (n + 1) x) -
              χ (rademacherSum (n + 1) x) * Φ (rademacherSum (n + 1) x)|) := by
          rw [← integral_uniformCubeMeasure_eq_cubeExpect,
            ← integral_uniformCubeMeasure_eq_cubeExpect, ← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ cubeExpect (fun _ : Ω[n + 1] ↦ ε / 8) := cubeExpect_mono fun x ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg (hχ_bounds _).1]
          by_cases hx : |rademacherSum (n + 1) x| ≤ R + 1
          · have h1 := hunif (rademacherSum (n + 1) x) (abs_le.mp hx)
            rw [Real.dist_eq, abs_sub_comm] at h1
            exact (mul_le_mul (hχ_bounds _).2 h1.le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          · push Not at hx; rw [hχ_zero _ hx.le, zero_mul]; positivity
      _ = ε / 8 := cubeExpect_const _
      _ < ε / 4 := by linarith
  have hterm3 : |cubeExpect (fun x : Ω[n + 1] ↦
          χ (rademacherSum (n + 1) x) * Φ (rademacherSum (n + 1) x)) -
        ∫ s : ℝ, χ s * Φ s ∂gaussianReal 0 1| < ε / 4 := by
    rw [← integral_uniformCubeMeasure_eq_cubeExpect]
    change |∫ x : Ω[n + 1], g_R (rademacherSum (n + 1) x) ∂uniformCubeMeasure (Fin (n + 1)) -
      ∫ s : ℝ, g_R (id s) ∂gaussianReal 0 1| < ε / 4
    rwa [← Real.dist_eq]
  have hterm4 :
      |∫ s : ℝ, χ s * Φ s ∂gaussianReal 0 1 - ∫ s : ℝ, Φ s ∂gaussianReal 0 1| < ε / 4 := by
    change |∫ s : ℝ, g_R s ∂gaussianReal 0 1 - ∫ s : ℝ, Φ s ∂gaussianReal 0 1| < ε / 4
    rw [← integral_sub (BoundedContinuousFunction.integrable (gaussianReal 0 1) g_R)
        (h_env_int.mono' hΦ_cont.aestronglyMeasurable (ae_of_all _ fun s ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact h_env_lim s)),
      show |∫ s : ℝ, g_R s - Φ s ∂gaussianReal 0 1| =
        |∫ s : ℝ, -(g_R s - Φ s) ∂gaussianReal 0 1| by rw [integral_neg, abs_neg],
      show (fun s : ℝ ↦ -(g_R s - Φ s)) =
        fun s : ℝ ↦ (1 - max 0 (min 1 ((K : ℝ) + 1 - |s|))) * Φ s by
        ext s; change -(χ s * Φ s - Φ s) = _; dsimp only [χ, R]; ring,
      abs_of_nonneg (integral_nonneg fun s ↦ mul_nonneg
        (sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _)))
        (Real.rpow_nonneg (norm_nonneg _) _))]
    exact hK2
  rw [Real.dist_eq]
  change |(cubeExpect fun x : Ω[n + 1] ↦ ‖∑ m : Fin M, c m * cubeProd (n + 1) (u m) x‖ ^ r) -
    ∫ s : ℝ, Φ s ∂gaussianReal 0 1| < ε
  calc |(cubeExpect fun x : Ω[n + 1] ↦ ‖∑ m : Fin M, c m * cubeProd (n + 1) (u m) x‖ ^ r) -
        ∫ s : ℝ, Φ s ∂gaussianReal 0 1|
      ≤ _ := abs_sub_le _ (cubeExpect fun x : Ω[n + 1] ↦
          χ (rademacherSum (n + 1) x) * ‖∑ m : Fin M, c m * cubeProd (n + 1) (u m) x‖ ^ r) _
    _ ≤ _ := add_le_add le_rfl (abs_sub_le _ (cubeExpect fun x : Ω[n + 1] ↦
          χ (rademacherSum (n + 1) x) * Φ (rademacherSum (n + 1) x)) _)
    _ ≤ _ := add_le_add le_rfl (add_le_add le_rfl (abs_sub_le _
          (∫ s : ℝ, χ s * Φ s ∂gaussianReal 0 1) _))
    _ < ε / 4 + (ε / 4 + (ε / 4 + ε / 4)) :=
        add_lt_add hterm1 (add_lt_add hterm2 (add_lt_add hterm3 hterm4))
    _ = ε := by ring

private lemma gaussian_hypercontractivity_exp_quad {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2)
    (M : ℕ) (c w : Fin M → ℂ) :
    (∫ x : ℝ, ‖∑ m : Fin M, c m *
        Complex.exp (Complex.I * (Real.sqrt (p - 1) : ℂ) * w m * (x : ℂ) -
          (Complex.I * (Real.sqrt (p - 1) : ℂ) * w m) ^ 2 / 2)‖ ^ (p / (p - 1))
        ∂gaussianReal 0 1) ^ (1 / (p / (p - 1))) ≤
      (∫ y : ℝ, ‖∑ m : Fin M, c m * Complex.exp (w m * (y : ℂ) - w m ^ 2 / 2)‖ ^ p
        ∂gaussianReal 0 1) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp₁
  set q : ℝ := p / (p - 1)
  have hlim_lhs := ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / q)).tendsto _).comp
    (tendsto_cubeExpect_norm_sum_cubeProd_rpow (div_pos hp_pos hp_sub) M c
      (fun m ↦ Complex.I * (Real.sqrt (p - 1) : ℂ) * w m))
  have hlim_rhs := ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).tendsto _).comp
    (tendsto_cubeExpect_norm_sum_cubeProd_rpow hp_pos M c w)
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  have hbb := cubeLpNormC_complexNoiseOp_beckner_dual_le hp₁ hp₂.le
    (fun x : Ω[n + 1] ↦ ∑ m : Fin M, c m * cubeProd (n + 1) (w m) x)
  rw [complexNoiseOp_sum_cubeProd] at hbb
  simpa only [cubeLpNormC_def] using hbb

/-! ### Section 3: Sharp Hausdorff–Young for Gaussian-Damped Trigonometric Polynomials -/

private def gaussianTrig (p : ℝ) (M : ℕ) (a : Fin M → ℂ) (η : Fin M → ℝ) (y : ℝ) : ℂ :=
  Complex.exp ((-y ^ 2 / (2 * p) : ℝ) : ℂ) *
    ∑ m : Fin M, a m * Complex.exp (-Complex.I * (η m : ℂ) * (y : ℂ))

private lemma memLp_ofReal_of_integrable_norm_rpow {r : ℝ} (hr : 0 < r) {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_int : Integrable (fun y : ℝ ↦ ‖g y‖ ^ r)) :
    MemLp g (ENNReal.ofReal r) volume := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top hg_meas, ENNReal.toReal_ofReal hr.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  rw [show (fun y : ℝ ↦ ‖g y‖ₑ ^ r) = fun y : ℝ ↦ ENNReal.ofReal (‖g y‖ ^ r) from funext fun y ↦ by
    rw [← ofReal_norm (g y), ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g y)) hr.le]]
  exact hg_int.lintegral_lt_top.ne

private lemma eLpNorm_ofReal_le_of_integral_rpow_le {p q C : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hC : 0 ≤ C) {f g : ℝ → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    (hg_meas : AEStronglyMeasurable g volume)
    (hfp : Integrable (fun y : ℝ ↦ ‖f y‖ ^ p)) (hgq : Integrable (fun ζ : ℝ ↦ ‖g ζ‖ ^ q))
    (hint : (∫ ζ : ℝ, ‖g ζ‖ ^ q) ^ (1 / q) ≤ C * (∫ y : ℝ, ‖f y‖ ^ p) ^ (1 / p)) :
    eLpNorm g (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  rw [← ofReal_lpNorm (memLp_ofReal_of_integrable_norm_rpow hp hf_meas hfp),
    ← ofReal_lpNorm (memLp_ofReal_of_integrable_norm_rpow hq hg_meas hgq),
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf_meas,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top hg_meas,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le,
    ← one_div, ← one_div, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal hint

private lemma integrable_gaussian_exp_mul {p : ℝ} (hp : 0 < p) (θ : ℝ) :
    Integrable (fun y : ℝ ↦
      Complex.exp ((-y ^ 2 / (2 * p) : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ))) := by
  refine (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * p))).mono'
    (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp,
    show ((-y ^ 2 / (2 * p) : ℝ) : ℂ).re = -(1 / (2 * p)) * y ^ 2 by rw [Complex.ofReal_re]; ring,
    show (-Complex.I * (θ : ℂ) * (y : ℂ)).re = 0 by simp [Complex.mul_re], Real.exp_zero, mul_one]

private lemma integral_gaussian_exp_mul {p : ℝ} (hp : 0 < p) (θ : ℝ) :
    ∫ y : ℝ, Complex.exp ((-y ^ 2 / (2 * p) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ)) =
      (Real.sqrt (2 * Real.pi * p) : ℂ) * Complex.exp (-(p / 2 : ℂ) * (θ : ℂ) ^ 2) := by
  have hb : (0 : ℝ) < ((1 / (2 * p) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  rw [show (fun y : ℝ ↦ Complex.exp ((-y ^ 2 / (2 * p) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ))) =
      fun y : ℝ ↦ Complex.exp (Complex.I * (-(θ : ℂ)) * (y : ℂ)) *
        Complex.exp (-((1 / (2 * p) : ℝ) : ℂ) * (y : ℂ) ^ 2) by
      ext y; rw [mul_comm]; congr 1
      · congr 1; ring
      · congr 1; rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
        congr 1; field_simp [hp.ne'],
    fourierIntegral_gaussian hb (-(θ : ℂ))]
  congr 1
  · rw [show (Real.pi : ℂ) / ((1 / (2 * p) : ℝ) : ℂ) = ((2 * Real.pi * p : ℝ) : ℂ) by
        rw [← Complex.ofReal_div]; congr 1; field_simp [hp.ne'],
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  · congr 1; have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    push_cast; field_simp [hp_ne]; ring

private lemma integrable_gaussianTrig {p : ℝ} (hp : 0 < p) (M : ℕ) (a : Fin M → ℂ)
    (η : Fin M → ℝ) :
    Integrable (gaussianTrig p M a η) := by
  rw [show gaussianTrig p M a η = fun y : ℝ ↦ ∑ m : Fin M, a m *
      (Complex.exp ((-y ^ 2 / (2 * p) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (η m : ℂ) * (y : ℂ))) by
    ext y; simp only [gaussianTrig, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring]
  exact integrable_finsetSum Finset.univ fun m _ ↦
    (integrable_gaussian_exp_mul hp (η m)).const_mul _

private lemma fourier_gaussianTrig {p : ℝ} (hp : 0 < p) (M : ℕ) (a : Fin M → ℂ)
    (η : Fin M → ℝ) (ζ : ℝ) :
    𝓕 (gaussianTrig p M a η) ζ =
      (Real.sqrt (2 * Real.pi * p) : ℂ) *
        ∑ m : Fin M, a m *
          Complex.exp (-(p / 2 : ℂ) * ((η m : ℂ) + 2 * (Real.pi : ℂ) * (ζ : ℂ)) ^ 2) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    show (fun y : ℝ ↦
          Complex.exp (↑(-2 * Real.pi * y * ζ) * Complex.I) • gaussianTrig p M a η y) =
        fun y : ℝ ↦ ∑ m : Fin M, a m *
          (Complex.exp ((-y ^ 2 / (2 * p) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((η m + 2 * Real.pi * ζ : ℝ) : ℂ) * (y : ℂ))) by
      ext y; rw [smul_eq_mul, gaussianTrig, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show Complex.exp (↑(-2 * Real.pi * y * ζ) * Complex.I) *
            (Complex.exp ((-y ^ 2 / (2 * p) : ℝ) : ℂ) *
              (a m * Complex.exp (-Complex.I * (η m : ℂ) * (y : ℂ)))) =
          a m * (Complex.exp ((-y ^ 2 / (2 * p) : ℝ) : ℂ) *
            (Complex.exp (↑(-2 * Real.pi * y * ζ) * Complex.I) *
              Complex.exp (-Complex.I * (η m : ℂ) * (y : ℂ)))) by ring,
        ← Complex.exp_add, show ↑(-2 * Real.pi * y * ζ) * Complex.I +
          -Complex.I * (η m : ℂ) * (y : ℂ) =
          -Complex.I * ((η m + 2 * Real.pi * ζ : ℝ) : ℂ) * (y : ℂ) by push_cast; ring],
    integral_finsetSum Finset.univ (fun m _ ↦
      (integrable_gaussian_exp_mul hp (η m + 2 * Real.pi * ζ)).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul, integral_gaussian_exp_mul hp (η m + 2 * Real.pi * ζ)]; push_cast; ring

private lemma becknerYoungConst_rpow_identity {p : ℝ} (hp₁ : 1 < p) :
    ((Real.sqrt (2 * Real.pi))⁻¹) ^ (1 / p) /
        ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi * p / Real.sqrt (p - 1)) *
          (2 * Real.pi * p) ^ (-(p / (p - 1)) / 2)) ^ (1 / (p / (p - 1))) =
      becknerYoungConst p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp₁
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos hp_sub
  have hconj : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp₁).mpr rfl
  have h1q : 1 / q = (p - 1) / p := by dsimp only [q]; field_simp [hp_pos.ne', hp_sub.ne']
  conv_rhs =>
    rw [becknerYoungConst_eq_of_holderConjugate hconj, Real.sqrt_eq_rpow,
      Real.div_rpow (Real.rpow_nonneg hp_pos.le _) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hq_pos.le]
  rw [show (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi * p / Real.sqrt (p - 1)) *
        (2 * Real.pi * p) ^ (-q / 2) =
      (2 * Real.pi) ^ (-(1 / (2 * (p - 1)))) * p ^ (1 - q / 2) * (p - 1) ^ (-(1 / 2 : ℝ)) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi_pos.le, Real.sqrt_eq_rpow,
        div_eq_mul_inv (2 * Real.pi * p), ← Real.rpow_neg hp_sub.le,
        Real.mul_rpow h2pi_pos.le hp_pos.le,
        show (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ((2 * Real.pi * p) * (p - 1) ^ (-(1 / 2 : ℝ))) *
            ((2 * Real.pi) ^ (-q / 2) * p ^ (-q / 2)) =
          ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi) ^ (1 : ℝ) * (2 * Real.pi) ^ (-q / 2)) *
            (p ^ (1 : ℝ) * p ^ (-q / 2)) * (p - 1) ^ (-(1 / 2 : ℝ)) by
          rw [Real.rpow_one, Real.rpow_one]; ring,
        ← Real.rpow_add h2pi_pos, ← Real.rpow_add h2pi_pos, ← Real.rpow_add hp_pos]
      congr 1; congr 1
      · congr 1; dsimp only [q]; field_simp [hp_sub.ne']; ring
      · congr 1; ring,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul h2pi_pos.le, ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_sub.le,
    Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi_pos.le, ← Real.rpow_mul h2pi_pos.le,
    show -(1 / 2 : ℝ) * (1 / p) = -(1 / (2 * (p - 1))) * (1 / q) by
      rw [h1q]; field_simp [hp_pos.ne', hp_sub.ne'],
    show q ^ (1 / q * (1 / 2)) = p ^ ((p - 1) / (2 * p)) * (p - 1) ^ (-((p - 1) / (2 * p))) by
      rw [h1q, show q = p * (p - 1)⁻¹ from div_eq_mul_inv p (p - 1),
        Real.mul_rpow hp_pos.le (inv_nonneg.mpr hp_sub.le),
        Real.inv_rpow hp_sub.le, ← Real.rpow_neg hp_sub.le]
      congr 1; · congr 1; ring
      · congr 1; ring,
    div_mul_eq_div_div, div_mul_eq_div_div,
    div_self (Real.rpow_pos_of_pos h2pi_pos _).ne', one_div, one_div,
    div_eq_mul_inv ((p ^ _)⁻¹), ← Real.rpow_neg hp_pos.le, ← Real.rpow_neg hp_sub.le]
  conv_rhs =>
    rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hp_pos.le, ← Real.rpow_neg hp_sub.le, neg_neg,
      ← mul_assoc, ← Real.rpow_add hp_pos]
  congr 1
  · congr 1; dsimp only [q]; field_simp [hp_pos.ne', hp_sub.ne']; ring
  · congr 1; dsimp only [q]; field_simp [hp_pos.ne', hp_sub.ne']

private lemma norm_rpow_le_of_exp_bound {r C c : ℝ} (hr : 0 < r) (hC : 0 ≤ C) {z : ℂ} {y : ℝ}
    (hz : ‖z‖ ≤ C * Real.exp (-c * y ^ 2)) :
    ‖‖z‖ ^ r‖ ≤ C ^ r * Real.exp (-(r * c) * y ^ 2) := by
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact (Real.rpow_le_rpow (norm_nonneg _) hz hr.le).trans_eq (by
    rw [Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring)

private lemma integrable_norm_rpow_of_exp_bound {r C c : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hc : 0 < c)
    {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_env : ∀ y : ℝ, ‖g y‖ ≤ C * Real.exp (-c * y ^ 2)) :
    Integrable (fun y : ℝ ↦ ‖g y‖ ^ r) :=
  ((integrable_exp_neg_mul_sq (mul_pos hr hc)).const_mul (C ^ r)).mono'
    ((Real.continuous_rpow_const hr.le).comp_aestronglyMeasurable hg_meas.norm)
    (ae_of_all _ fun y ↦ norm_rpow_le_of_exp_bound hr hC (hg_env y))

private lemma gaussianTrig_norm_rpow_eq {p : ℝ} (hp : 0 < p) (M : ℕ) (a : Fin M → ℂ)
    (η : Fin M → ℝ) :
    (∫ y : ℝ, ‖∑ m : Fin M, (a m * Complex.exp (-(η m : ℂ) ^ 2 / 2)) *
        Complex.exp ((-Complex.I * (η m : ℂ)) * (y : ℂ) -
          (-Complex.I * (η m : ℂ)) ^ 2 / 2)‖ ^ p ∂gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ y : ℝ, ‖gaussianTrig p M a η y‖ ^ p := by
  have hrhs_pt : ∀ y : ℝ,
      ‖∑ m : Fin M, (a m * Complex.exp (-(η m : ℂ) ^ 2 / 2)) *
          Complex.exp ((-Complex.I * (η m : ℂ)) * (y : ℂ) -
            (-Complex.I * (η m : ℂ)) ^ 2 / 2)‖ ^ p =
        Real.exp (y ^ 2 / 2) * ‖gaussianTrig p M a η y‖ ^ p := fun y ↦ by
    rw [show ∑ m : Fin M, (a m * Complex.exp (-(η m : ℂ) ^ 2 / 2)) *
          Complex.exp ((-Complex.I * (η m : ℂ)) * (y : ℂ) - (-Complex.I * (η m : ℂ)) ^ 2 / 2) =
        ∑ m : Fin M, a m * Complex.exp (-Complex.I * (η m : ℂ) * (y : ℂ)) by
        refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [mul_assoc, ← Complex.exp_add]; congr 2
        rw [show (-Complex.I * (η m : ℂ)) ^ 2 = -((η m : ℂ) ^ 2) by
          rw [mul_pow, neg_sq, Complex.I_sq]; ring]; ring,
      show ‖gaussianTrig p M a η y‖ = Real.exp (-y ^ 2 / (2 * p)) *
        ‖∑ m : Fin M, a m * Complex.exp (-Complex.I * (η m : ℂ) * (y : ℂ))‖ by
        dsimp only [gaussianTrig]; rw [norm_mul, Complex.norm_exp, Complex.ofReal_re],
      Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul,
      ← mul_assoc, ← Real.exp_add, show y ^ 2 / 2 + -y ^ 2 / (2 * p) * p = 0 by
        field_simp [hp.ne']; ring, Real.exp_zero, one_mul]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    show (fun y : ℝ ↦ gaussianPDFReal 0 1 y •
          ‖∑ m : Fin M, (a m * Complex.exp (-(η m : ℂ) ^ 2 / 2)) *
            Complex.exp ((-Complex.I * (η m : ℂ)) * (y : ℂ) -
              (-Complex.I * (η m : ℂ)) ^ 2 / 2)‖ ^ p) =
        fun y : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * ‖gaussianTrig p M a η y‖ ^ p by
      ext y; rw [smul_eq_mul, hrhs_pt y, gaussianPDFReal]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
            (Real.exp (y ^ 2 / 2) * ‖gaussianTrig p M a η y‖ ^ p) =
          (Real.sqrt (2 * Real.pi))⁻¹ *
            ((Real.exp (-y ^ 2 / 2) * Real.exp (y ^ 2 / 2)) * ‖gaussianTrig p M a η y‖ ^ p) by ring,
        ← Real.exp_add, show -y ^ 2 / 2 + y ^ 2 / 2 = 0 by ring, Real.exp_zero, one_mul],
    integral_const_mul]

private lemma integrable_gaussianTrig_norm_rpow {p : ℝ} (hp : 0 < p) (M : ℕ) (a : Fin M → ℂ)
    (η : Fin M → ℝ) :
    Integrable (fun y : ℝ ↦ ‖gaussianTrig p M a η y‖ ^ p) := by
  refine integrable_norm_rpow_of_exp_bound hp
    (Finset.sum_nonneg (s := Finset.univ) fun m _ ↦ norm_nonneg (a m))
    (by positivity : (0 : ℝ) < 1 / (2 * p))
    (by unfold gaussianTrig; fun_prop : Continuous (gaussianTrig p M a η)).aestronglyMeasurable
    fun y ↦ ?_
  rw [gaussianTrig, norm_mul, Complex.norm_exp, Complex.ofReal_re,
    show -(1 / (2 * p)) * y ^ 2 = -y ^ 2 / (2 * p) by ring, mul_comm (∑ m : Fin M, ‖a m‖)]
  refine mul_le_mul_of_nonneg_left
    ((norm_sum_le Finset.univ fun m : Fin M ↦
      a m * Complex.exp (-Complex.I * (η m : ℂ) * (y : ℂ))).trans
      (Finset.sum_le_sum fun m _ ↦ ?_)) (Real.exp_pos _).le
  rw [norm_mul, Complex.norm_exp, show (-Complex.I * (η m : ℂ) * (y : ℂ)).re = 0 by
    simp [Complex.mul_re], Real.exp_zero, mul_one]

private lemma continuous_fourier_of_integrable {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

private lemma integrable_fourier_gaussianTrig_norm_rpow {p : ℝ} (hp₁ : 1 < p)
    (M : ℕ) (a : Fin M → ℂ) (η : Fin M → ℝ) :
    Integrable (fun ζ : ℝ ↦ ‖𝓕 (gaussianTrig p M a η) ζ‖ ^ (p / (p - 1))) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp₁
  refine integrable_norm_rpow_of_exp_bound (div_pos hp_pos hp_sub)
    (C := Real.sqrt (2 * Real.pi * p) * ∑ m : Fin M, ‖a m‖ * Real.exp ((p / 2) * η m ^ 2))
    (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity))
    (by positivity : (0 : ℝ) < p * Real.pi ^ 2)
    (continuous_fourier_of_integrable (integrable_gaussianTrig hp_pos M a η)).aestronglyMeasurable
    fun ζ ↦ ?_
  rw [fourier_gaussianTrig hp_pos M a η ζ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc (Real.sqrt (2 * Real.pi * p))]
  refine mul_le_mul_of_nonneg_left
    ((norm_sum_le Finset.univ fun m : Fin M ↦
      a m * Complex.exp (-(p / 2 : ℂ) * ((η m : ℂ) + 2 * (Real.pi : ℂ) * (ζ : ℂ)) ^ 2)).trans ?_)
    (Real.sqrt_nonneg _)
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [norm_mul, Complex.norm_exp, mul_assoc ‖a m‖, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hre : (-(p / 2 : ℂ) * ((η m : ℂ) + 2 * (Real.pi : ℂ) * (ζ : ℂ)) ^ 2).re =
      -(p / 2) * (η m + 2 * Real.pi * ζ) ^ 2 := by
    have : -(p / 2 : ℂ) * ((η m : ℂ) + 2 * (Real.pi : ℂ) * (ζ : ℂ)) ^ 2 =
        ((-(p / 2) * (η m + 2 * Real.pi * ζ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hre]; nlinarith [sq_nonneg (η m + Real.pi * ζ), sq_nonneg (η m), sq_nonneg ζ]

private lemma eLpNorm_fourier_gaussianTrig_le {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2)
    (M : ℕ) (a : Fin M → ℂ) (η : Fin M → ℝ) :
    eLpNorm (𝓕 (gaussianTrig p M a η)) (ENNReal.ofReal (p / (p - 1))) volume ≤
      ENNReal.ofReal (becknerYoungConst p) *
        eLpNorm (gaussianTrig p M a η) (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp₁
  set q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos hp_sub
  set γ : ℝ := Real.sqrt (p - 1)
  have hγ_sq : γ ^ 2 = p - 1 := Real.sq_sqrt hp_sub.le
  set f := gaussianTrig p M a η
  have hf_int : Integrable f := integrable_gaussianTrig hp_pos M a η
  have hf_cont : Continuous f := by dsimp only [f]; unfold gaussianTrig; fun_prop
  let w : Fin M → ℂ := fun m ↦ -Complex.I * (η m : ℂ)
  let c : Fin M → ℂ := fun m ↦ a m * Complex.exp (-(η m : ℂ) ^ 2 / 2)
  have hgh := gaussian_hypercontractivity_exp_quad hp₁ hp₂ M c w
  have hlhs_pt : ∀ x : ℝ,
      ‖∑ m : Fin M, c m * Complex.exp (Complex.I * (γ : ℂ) * w m * (x : ℂ) -
        (Complex.I * (γ : ℂ) * w m) ^ 2 / 2)‖ ^ q =
      Real.exp (x ^ 2 / 2) * (2 * Real.pi * p) ^ (-q / 2) *
        ‖𝓕 f (-(γ / (2 * Real.pi * p)) * x)‖ ^ q := fun x ↦ by
    set ζ : ℝ := -(γ / (2 * Real.pi * p)) * x
    have hsum :
        ∑ m : Fin M, c m * Complex.exp (Complex.I * (γ : ℂ) * w m * (x : ℂ) -
          (Complex.I * (γ : ℂ) * w m) ^ 2 / 2) =
        Complex.exp (((γ ^ 2 / (2 * p)) * x ^ 2 : ℝ) : ℂ) *
          ((Real.sqrt (2 * Real.pi * p) : ℂ)⁻¹ * 𝓕 f ζ) := by
      rw [fourier_gaussianTrig hp_pos M a η ζ,
        ← mul_assoc ((Real.sqrt (2 * Real.pi * p) : ℂ)⁻¹),
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'),
        one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [c, w]
      rw [mul_assoc (a m), ← Complex.exp_add, mul_left_comm (Complex.exp _), ← Complex.exp_add]
      congr 2
      rw [show Complex.I * (γ : ℂ) * (-Complex.I * (η m : ℂ)) = (γ : ℂ) * (η m : ℂ) by
          calc Complex.I * (γ : ℂ) * (-Complex.I * (η m : ℂ))
              = -(Complex.I * Complex.I) * (γ : ℂ) * (η m : ℂ) := by ring
            _ = (γ : ℂ) * (η m : ℂ) := by rw [Complex.I_mul_I]; ring,
        show (η m : ℂ) + 2 * (Real.pi : ℂ) * (ζ : ℂ) =
          (η m : ℂ) - ((γ : ℂ) / (p : ℂ)) * (x : ℂ) by
          dsimp only [ζ]; push_cast
          have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
          field_simp [hpi_ne, hp_ne]; ring]
      have hγ_c : (γ : ℂ) ^ 2 = (p : ℂ) - 1 := by exact_mod_cast hγ_sq
      have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
      push_cast; field_simp [hp_ne]
      linear_combination -(p : ℂ) * (η m : ℂ) ^ 2 * hγ_c
    rw [hsum, norm_mul, norm_mul, Complex.norm_exp, Complex.ofReal_re, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.mul_rpow (Real.exp_pos _).le (by positivity),
      Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _),
      ← Real.exp_mul, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul (by positivity), ← mul_assoc,
      show γ ^ 2 / (2 * p) * x ^ 2 * q = x ^ 2 / 2 by
        rw [hγ_sq]; dsimp only [q]; field_simp [hp_pos.ne', hp_sub.ne'],
      show -(1 / 2 : ℝ) * q = -q / 2 by ring]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    show (fun x : ℝ ↦ gaussianPDFReal 0 1 x •
          ‖∑ m : Fin M, c m * Complex.exp (Complex.I * (γ : ℂ) * w m * (x : ℂ) -
            (Complex.I * (γ : ℂ) * w m) ^ 2 / 2)‖ ^ q) =
        fun x : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi * p) ^ (-q / 2)) *
          ‖𝓕 f (-(γ / (2 * Real.pi * p)) * x)‖ ^ q by
      ext x; rw [smul_eq_mul, hlhs_pt x, gaussianPDFReal]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
            (Real.exp (x ^ 2 / 2) * (2 * Real.pi * p) ^ (-q / 2) *
              ‖𝓕 f (-(γ / (2 * Real.pi * p)) * x)‖ ^ q) =
          ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi * p) ^ (-q / 2)) *
            (Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 2)) *
            ‖𝓕 f (-(γ / (2 * Real.pi * p)) * x)‖ ^ q by ring,
        ← Real.exp_add, show -x ^ 2 / 2 + x ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one],
    integral_const_mul,
    Measure.integral_comp_mul_left (fun ζ : ℝ ↦ ‖𝓕 f ζ‖ ^ q) (-(γ / (2 * Real.pi * p))),
    smul_eq_mul, inv_neg, abs_neg, abs_of_pos (by positivity), inv_div,
    show ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi * p) ^ (-q / 2)) *
        ((2 * Real.pi * p / γ) * ∫ ζ : ℝ, ‖𝓕 f ζ‖ ^ q) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi * p / γ) * (2 * Real.pi * p) ^ (-q / 2)) *
        ∫ ζ : ℝ, ‖𝓕 f ζ‖ ^ q by ring,
    gaussianTrig_norm_rpow_eq hp_pos M a η,
    Real.mul_rpow (by positivity)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    Real.mul_rpow (by positivity)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hgh
  refine eLpNorm_ofReal_le_of_integral_rpow_le hp_pos hq_pos (becknerYoungConst_pos hp₁).le
    hf_cont.aestronglyMeasurable (continuous_fourier_of_integrable hf_int).aestronglyMeasurable
    (integrable_gaussianTrig_norm_rpow hp_pos M a η)
    (integrable_fourier_gaussianTrig_norm_rpow hp₁ M a η) ?_
  dsimp only [q] at hgh ⊢
  calc (∫ ζ : ℝ, ‖𝓕 f ζ‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))
      ≤ (((Real.sqrt (2 * Real.pi))⁻¹) ^ (1 / p) * (∫ y : ℝ, ‖f y‖ ^ p) ^ (1 / p)) /
          ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi * p / γ) *
            (2 * Real.pi * p) ^ (-(p / (p - 1)) / 2)) ^ (1 / (p / (p - 1))) :=
        (le_div_iff₀' (by positivity)).mpr (by simpa [mul_comm] using hgh)
    _ = becknerYoungConst p * (∫ y : ℝ, ‖f y‖ ^ p) ^ (1 / p) := by
        rw [mul_div_right_comm]; congr 1; exact becknerYoungConst_rpow_identity hp₁

/-! ### Section 4: Extension to Compactly Supported Continuous Functions via Fejér Means -/

private lemma exists_gaussianTrig_approx_of_hasCompactSupport {p : ℝ} (hp : 0 < p) {φ : ℝ → ℂ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ y : ℝ, ‖φ y‖ ≤ K * Real.exp (-y ^ 2 / (2 * p))) ∧
      ∀ n : ℕ, ∃ (M_n : ℕ) (a_n : Fin M_n → ℂ) (η_n : Fin M_n → ℝ),
        (∀ y : ℝ, ‖gaussianTrig p M_n a_n η_n y‖ ≤ K * Real.exp (-y ^ 2 / (2 * p))) ∧
        (∀ y : ℝ, |y| ≤ max (hφ_supp.isCompact.isBounded.subset_ball 0).choose 1 + (n : ℝ) + 1 →
          ‖gaussianTrig p M_n a_n η_n y - φ y‖ ≤ ((n : ℝ) + 1)⁻¹) := by
  let R₀ := (hφ_supp.isCompact.isBounded.subset_ball 0).choose
  have hR₀ := (hφ_supp.isCompact.isBounded.subset_ball 0).choose_spec
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hφ_zero : ∀ y : ℝ, R ≤ |y| → φ y = 0 := fun y hy ↦ by
    by_contra hne; have hball := hR₀ (subset_tsupport φ hne)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball; linarith [le_max_left R₀ 1]
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hφ_cont.continuousOn
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith, hR_pos.le⟩)
  have hφ_bdd : ∀ y : ℝ, ‖φ y‖ ≤ M := fun y ↦ by
    by_cases hy : |y| ≤ R; · exact hM y (abs_le.mp hy)
    · push Not at hy; rw [hφ_zero y hy.le, norm_zero]; exact hM_nn
  let ψ : ℝ → ℂ := fun y ↦ Complex.exp ((y ^ 2 / (2 * p) : ℝ) : ℂ) * φ y
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hψ_zero : ∀ y : ℝ, R ≤ |y| → ψ y = 0 := fun y hy ↦ by simp [ψ, hφ_zero y hy]
  let K : ℝ := Real.exp (R ^ 2 / (2 * p)) * M
  have hK_nn : 0 ≤ K := by positivity
  have hexp_le : ∀ y : ℝ, |y| ≤ R → Real.exp (y ^ 2 / (2 * p)) ≤ Real.exp (R ^ 2 / (2 * p)) :=
    fun y hy ↦ Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (sq_le_sq.mpr (by rwa [abs_of_pos hR_pos])) (by positivity))
  have hψ_bdd : ∀ y : ℝ, ‖ψ y‖ ≤ K := fun y ↦ by
    by_cases hy : |y| ≤ R
    · dsimp only [ψ, K]; rw [norm_mul, Complex.norm_exp, Complex.ofReal_re]
      exact mul_le_mul (hexp_le y hy) (hφ_bdd y) (norm_nonneg _) (Real.exp_pos _).le
    · push Not at hy; rw [hψ_zero y hy.le, norm_zero]; exact hK_nn
  refine ⟨K, hK_nn, fun y ↦ ?_, fun n ↦ ?_⟩
  · by_cases hy : |y| ≤ R
    · exact (hφ_bdd y).trans (by
        calc M = M * (Real.exp (y ^ 2 / (2 * p)) * Real.exp (-y ^ 2 / (2 * p))) := by
              rw [← Real.exp_add, show y ^ 2 / (2 * p) + -y ^ 2 / (2 * p) = 0 by ring,
                Real.exp_zero, mul_one]
          _ ≤ K * Real.exp (-y ^ 2 / (2 * p)) := by
              dsimp only [K]; rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right ((mul_comm M _).trans_le
                (mul_le_mul_of_nonneg_right (hexp_le y hy) hM_nn)) (Real.exp_pos _).le)
    · push Not at hy; rw [hφ_zero y hy.le, norm_zero]; positivity
  · let L : ℝ := R + (n : ℝ) + 1
    have hL_gt_R : R < L := by dsimp only [L]; linarith
    have h2L_pos : Fact (0 < 2 * L) := ⟨by linarith⟩
    have hper : ψ (-L) = ψ (-L + 2 * L) := by
      rw [hψ_zero (-L) (by rw [abs_neg, abs_of_pos (by linarith)]; exact hL_gt_R.le),
        hψ_zero (-L + 2 * L)
          (by rw [show -L + 2 * L = L by ring, abs_of_pos (by linarith)]; exact hL_gt_R.le)]
    let g_L : C(AddCircle (2 * L), ℂ) :=
      ⟨AddCircle.liftIoc (2 * L) (-L) ψ, AddCircle.liftIoc_continuous hper hψ_cont.continuousOn⟩
    obtain ⟨N_n, hN_n⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp
      (AddCircle.tendstoUniformly_circleCesaroMean g_L) ((n : ℝ) + 1)⁻¹ (by positivity))
    let s : Finset ℤ := Finset.Ioo (-(N_n : ℤ)) N_n
    let a_n : Fin s.card → ℂ := fun m ↦
      ((1 - |((s.equivFin.symm m).1 : ℝ)| / N_n : ℝ) : ℂ) * fourierCoeff g_L (s.equivFin.symm m).1
    let η_n : Fin s.card → ℝ := fun m ↦ -Real.pi * ((s.equivFin.symm m).1 : ℝ) / L
    have htrig_eq : ∀ y : ℝ, gaussianTrig p s.card a_n η_n y =
        Complex.exp ((-y ^ 2 / (2 * p) : ℝ) : ℂ) *
          AddCircle.circleCesaroMean N_n g_L (y : AddCircle (2 * L)) := fun y ↦ by
      dsimp only [gaussianTrig]; congr 1
      rw [AddCircle.circleCesaroMean_eq_sum, ← Finset.sum_coe_sort s, ← (s.equivFin.symm).sum_comp]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [a_n, η_n]
      rw [smul_eq_mul, smul_eq_mul, fourier_coe_apply,
        show Complex.exp
            (-Complex.I * ((-Real.pi * ((s.equivFin.symm m).1 : ℝ) / L : ℝ) : ℂ) * (y : ℂ)) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s.equivFin.symm m).1 : ℂ) * (y : ℂ) /
            ((2 * L : ℝ) : ℂ)) by
          congr 1; have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
          push_cast; field_simp [hL_ne]]; ring
    refine ⟨s.card, a_n, η_n, fun y ↦ ?_, fun y hy ↦ ?_⟩
    · rw [htrig_eq y, norm_mul, Complex.norm_exp, Complex.ofReal_re, mul_comm,
        ← AddCircle.coe_circleCesaroMeanContinuousMap]
      exact mul_le_mul_of_nonneg_right
        (((AddCircle.circleCesaroMeanContinuousMap N_n g_L).norm_coe_le_norm
          (y : AddCircle (2 * L))).trans
          ((AddCircle.norm_circleCesaroMeanContinuousMap_le N_n g_L).trans
            ((ContinuousMap.norm_le _ hK_nn).mpr fun z ↦ by
              dsimp only [g_L, ContinuousMap.coe_mk]
              rw [← AddCircle.coe_equivIoc (y := z),
                AddCircle.liftIoc_coe_apply (AddCircle.equivIoc (2 * L) (-L) z).2]
              exact hψ_bdd _)))
        (Real.exp_pos _).le
    · have hg_L_eq : g_L (y : AddCircle (2 * L)) = ψ y := by
        obtain ⟨hy1, hy2⟩ := abs_le.mp hy
        dsimp only [g_L, ContinuousMap.coe_mk]
        rcases eq_or_lt_of_le hy1 with rfl | hlt
        · exact (AddCircle.liftIoc_eq_liftIco hper).symm ▸
            AddCircle.liftIco_coe_apply ⟨le_rfl, by dsimp only [L]; linarith⟩
        · exact AddCircle.liftIoc_coe_apply ⟨hlt, by dsimp only [L]; linarith⟩
      rw [htrig_eq y, show φ y = Complex.exp ((-y ^ 2 / (2 * p) : ℝ) : ℂ) *
            g_L (y : AddCircle (2 * L)) by
          rw [hg_L_eq]; dsimp only [ψ]; rw [← mul_assoc, ← Complex.exp_add,
            show ((-y ^ 2 / (2 * p) : ℝ) : ℂ) + ((y ^ 2 / (2 * p) : ℝ) : ℂ) = 0 by push_cast; ring,
            Complex.exp_zero, one_mul], ← mul_sub, norm_mul, Complex.norm_exp, Complex.ofReal_re]
      have hdist := hN_n N_n le_rfl (y : AddCircle (2 * L)); rw [dist_comm, dist_eq_norm] at hdist
      exact (mul_le_mul ((Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [sq_nonneg y]) (by positivity))).trans_eq Real.exp_zero) hdist.le
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma tendsto_integral_norm_rpow_zero {r C c : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hc : 0 < c)
    {g : ℕ → ℝ → ℂ} (hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) volume)
    (hg_env : ∀ (n : ℕ) (y : ℝ), ‖g n y‖ ≤ C * Real.exp (-c * y ^ 2))
    (hg_lim : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ g n y) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ y : ℝ, ‖g n y‖ ^ r) atTop (𝓝 0) := by
  simpa using tendsto_integral_of_dominated_convergence (F := fun n y ↦ ‖g n y‖ ^ r)
    (f := fun _ : ℝ ↦ 0) (fun y : ℝ ↦ C ^ r * Real.exp (-(r * c) * y ^ 2))
    (fun n : ℕ ↦ (Real.continuous_rpow_const hr.le).comp_aestronglyMeasurable (hg_meas n).norm)
    ((integrable_exp_neg_mul_sq (mul_pos hr hc)).const_mul (C ^ r))
    (fun n : ℕ ↦ ae_of_all _ fun y ↦ norm_rpow_le_of_exp_bound hr hC (hg_env n y))
    (ae_of_all _ fun y ↦ by
      rw [← show ‖(0 : ℂ)‖ ^ r = 0 by simp [Real.zero_rpow hr.ne']]
      exact ((Real.continuous_rpow_const hr.le).tendsto _).comp
        ((continuous_norm.tendsto _).comp (hg_lim y)))

private lemma tendsto_eLpNorm_ofReal_zero {r C c : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hc : 0 < c)
    {g : ℕ → ℝ → ℂ} (hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) volume)
    (hg_env : ∀ (n : ℕ) (y : ℝ), ‖g n y‖ ≤ C * Real.exp (-c * y ^ 2))
    (hg_lim : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ g n y) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ eLpNorm (g n) (ENNReal.ofReal r) volume) atTop (𝓝 0) := by
  refine (((show ENNReal.ofReal ((0 : ℝ) ^ (1 / r)) = 0 by
      rw [Real.zero_rpow (one_div_ne_zero hr.ne'), ENNReal.ofReal_zero]) ▸
      (ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const (by positivity))).tendsto 0 :
      Tendsto (fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 / r))) (𝓝 0) (𝓝 0)).comp
    (tendsto_integral_norm_rpow_zero hr hC hc hg_meas hg_env hg_lim)).congr'
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← ofReal_lpNorm (memLp_ofReal_of_integrable_norm_rpow hr (hg_meas n)
      (integrable_norm_rpow_of_exp_bound hr hC hc (hg_meas n) (hg_env n))),
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hr).ne'
      ENNReal.ofReal_ne_top (hg_meas n), ENNReal.toReal_ofReal hr.le, one_div]

private lemma eLpNorm_fourier_of_hasCompactSupport_le {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2)
    {φ : ℝ → ℂ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    eLpNorm (𝓕 φ) (ENNReal.ofReal (p / (p - 1))) volume ≤
      ENNReal.ofReal (becknerYoungConst p) * eLpNorm φ (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  obtain ⟨K, hK_nn, hφ_env, h_approx⟩ :=
    exists_gaussianTrig_approx_of_hasCompactSupport hp_pos hφ_cont hφ_supp
  choose M_n a_n η_n hf_env hf_pt using h_approx
  let f : ℕ → ℝ → ℂ := fun n ↦ gaussianTrig p (M_n n) (a_n n) (η_n n)
  have hf_int : ∀ n : ℕ, Integrable (f n) := fun n ↦ integrable_gaussianTrig hp_pos _ _ _
  have hφ_int : Integrable φ := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  have h_pt_lim : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ f n y - φ y) atTop (𝓝 0) := fun y ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N_y, hN_y⟩ := exists_nat_ge (max |y| ε⁻¹)
    filter_upwards [eventually_ge_atTop N_y] with n hn
    have hn_real : max |y| ε⁻¹ ≤ (n : ℝ) := hN_y.trans (by exact_mod_cast hn)
    have hR_nn : (0 : ℝ) ≤ max (hφ_supp.isCompact.isBounded.subset_ball 0).choose 1 :=
      le_trans zero_le_one (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, sub_zero, abs_norm]
    exact (hf_pt n y (by linarith [(le_max_left _ _).trans hn_real])).trans_lt
      ((inv_lt_comm₀ (by positivity) hε).mpr (by linarith [(le_max_right _ _).trans hn_real]))
  have h_diff_bound : ∀ (n : ℕ) (y : ℝ),
      ‖f n y - φ y‖ ≤ (2 * K) * Real.exp (-(1 / (2 * p)) * y ^ 2) := fun n y ↦ by
    rw [show -(1 / (2 * p)) * y ^ 2 = -y ^ 2 / (2 * p) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add (hf_env n y) (hφ_env y)).trans_eq (by ring))
  have h_L1_lim : Tendsto (fun n : ℕ ↦ ∫ y : ℝ, ‖f n y - φ y‖) atTop (𝓝 0) := by
    simpa using tendsto_integral_norm_rpow_zero zero_lt_one (by positivity)
      (by positivity : (0 : ℝ) < 1 / (2 * p))
      (fun n ↦ (Integrable.sub (hf_int n) hφ_int).aestronglyMeasurable) h_diff_bound h_pt_lim
  calc eLpNorm (𝓕 φ) (ENNReal.ofReal (p / (p - 1))) volume
      ≤ atTop.liminf fun n ↦ eLpNorm (𝓕 (f n)) (ENNReal.ofReal (p / (p - 1))) volume :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm
          (fun n ↦ (continuous_fourier_of_integrable (hf_int n)).aestronglyMeasurable)
          _ (continuous_fourier_of_integrable hφ_int).aestronglyMeasurable (ae_of_all _ fun ξ ↦ by
            rw [tendsto_iff_norm_sub_tendsto_zero]
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_L1_lim
            have hadd := congr_fun (VectorFourier.fourierIntegral_add
              Real.continuous_fourierChar (innerSL ℝ).continuous₂
              ((hf_int n).sub hφ_int) hφ_int) ξ
            rw [show (f n - φ) + φ = f n from sub_add_cancel _ _] at hadd
            change 𝓕 (f n) ξ = 𝓕 (f n - φ) ξ + 𝓕 φ ξ at hadd
            rw [hadd, add_sub_cancel_right]
            exact Real.norm_fourier_le_integral_norm (f n - φ) ξ)
    _ ≤ atTop.liminf fun n ↦ ENNReal.ofReal (becknerYoungConst p) *
          (eLpNorm φ (ENNReal.ofReal p) volume + eLpNorm (f n - φ) (ENNReal.ofReal p) volume) := by
        refine liminf_le_liminf (Eventually.of_forall fun n ↦
          (eLpNorm_fourier_gaussianTrig_le hp₁ hp₂ _ _ _).trans ?_)
        gcongr; rw [show gaussianTrig p (M_n n) (a_n n) (η_n n) = φ + (f n - φ) from
          (add_sub_cancel φ (f n)).symm]
        exact eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp₁.le)
    _ = ENNReal.ofReal (becknerYoungConst p) * eLpNorm φ (ENNReal.ofReal p) volume := by
        simpa using (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add
          (tendsto_eLpNorm_ofReal_zero hp_pos (by positivity)
            (by positivity : (0 : ℝ) < 1 / (2 * p))
            (fun n ↦ (Integrable.sub (hf_int n) hφ_int).aestronglyMeasurable)
            h_diff_bound h_pt_lim))
          (Or.inr ENNReal.ofReal_ne_top)).liminf_eq

private lemma lp_norm_le_of_eLpNorm_le {p q : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (f : Lp ℂ p (volume : Measure ℝ)) (g : Lp ℂ q (volume : Measure ℝ))
    (h : eLpNorm g q volume ≤ ENNReal.ofReal C * eLpNorm f p volume) : ‖g‖ ≤ C * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC ENNReal.toReal_nonneg), ENNReal.ofReal_mul hC,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact h

end SharpHausdorffYoungAux

/-! ### Section 5: Public `Lp` and `SchwartzMap` Sharp Hausdorff–Young Theorems -/

namespace MeasureTheory

open SharpHausdorffYoungAux

/-- **Beckner's sharp 1D Hausdorff–Young `eLpNorm` inequality on `L^p(ℝ)`**: for `1 < p ≤ 2`
and any `f ∈ L^p(ℝ)`, `eLpNorm (fourierTransformLp ℝ p hp₂ f) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm f p volume`. -/
theorem eLpNorm_fourierTransformLp_real_le_becknerYoungConst {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (f : Lp ℂ p (volume : Measure ℝ)) :
    eLpNorm (fourierTransformLp ℝ p hp₂ f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm f p volume := by
  rcases eq_or_lt_of_le hp₂ with rfl | hp₂_lt
  · rw [ENNReal.toReal_ofNat, becknerYoungConst_two, ENNReal.ofReal_one, one_mul]
    exact eLpNorm_fourierTransformLp_le le_rfl f
  · have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
    have hp₀_gt : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_ne_top).mpr hp₁
    have hp₀_lt : p.toReal < 2 := by
      simpa using (ENNReal.toReal_lt_toReal hp_ne_top ENNReal.ofNat_ne_top).mpr hp₂_lt
    have hq_ne_top : p.conjExponent ≠ ∞ :=
      (ENNReal.HolderConjugate.ne_top_iff_ne_one p.conjExponent p).mpr hp₁.ne'
    have hconj_real : p.toReal.HolderConjugate p.conjExponent.toReal :=
      ENNReal.HolderConjugate.toReal hp₀_gt
    set C : ℝ := becknerYoungConst p.toReal
    have hC_pos : 0 < C := becknerYoungConst_pos hp₀_gt
    suffices hnorm : ‖fourierTransformLp ℝ p hp₂ f‖ ≤ C * ‖f‖ by
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f), ← ENNReal.ofReal_mul hC_pos.le]
      exact ENNReal.ofReal_le_ofReal hnorm
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨φ, hφ_supp, hφ_sub, hφ_cont, hφ_mem⟩ :=
      (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hp_ne_top
        (ENNReal.ofReal_pos.mpr (div_pos hδ (by positivity : 0 < 1 + C))).ne'
    let g : Lp ℂ p (volume : Measure ℝ) := hφ_mem.toLp φ
    have hfg_dist : ‖f - g‖ ≤ δ / (1 + C) := by
      rw [Lp.norm_def, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact (eLpNorm_congr_ae ((Lp.coeFn_sub f g).trans
        (EventuallyEq.rfl.sub hφ_mem.coeFn_toLp))).trans_le hφ_sub
    have hTg_norm : ‖fourierTransformLp ℝ p hp₂ g‖ ≤ C * ‖g‖ := by
      refine lp_norm_le_of_eLpNorm_le hC_pos.le g _ ?_
      rw [eLpNorm_congr_ae (fourierTransformLp_eq_fourier_ae hp₂
            (hφ_cont.integrable_of_hasCompactSupport hφ_supp) hφ_mem),
        eLpNorm_congr_ae hφ_mem.coeFn_toLp,
        show p.conjExponent = ENNReal.ofReal (p.toReal / (p.toReal - 1)) by
          rw [← hconj_real.conjugate_eq, ENNReal.ofReal_toReal hq_ne_top]]
      conv_rhs => rw [← ENNReal.ofReal_toReal hp_ne_top]
      exact eLpNorm_fourier_of_hasCompactSupport_le hp₀_gt hp₀_lt hφ_cont hφ_supp
    have hT_diff : ‖fourierTransformLp ℝ p hp₂ (f - g)‖ ≤ ‖f - g‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by
        simpa using mul_le_mul_of_nonneg_right
          (norm_fourierTransformLp_le hp₂) (norm_nonneg (f - g)))
    calc ‖fourierTransformLp ℝ p hp₂ f‖
        ≤ ‖fourierTransformLp ℝ p hp₂ (f - g)‖ + ‖fourierTransformLp ℝ p hp₂ g‖ := by
          conv_lhs => rw [← sub_add_cancel f g, map_add]
          exact norm_add_le _ _
      _ ≤ ‖f - g‖ + C * (‖f‖ + ‖f - g‖) := (add_le_add hT_diff hTg_norm).trans (by
          gcongr; exact (norm_sub_le f (f - g)).trans_eq' (by rw [sub_sub_self]))
      _ ≤ C * ‖f‖ + (1 + C) * (δ / (1 + C)) := by
          rw [show ‖f - g‖ + C * (‖f‖ + ‖f - g‖) = C * ‖f‖ + (1 + C) * ‖f - g‖ by ring]; gcongr
      _ = C * ‖f‖ + δ := by field_simp [(by positivity : 1 + C ≠ 0)]

/-- **Beckner's sharp 1D Hausdorff–Young operator norm bound on `L^p(ℝ)`**: for `1 < p ≤ 2`,
`‖fourierTransformLp ℝ p hp₂‖ ≤ becknerYoungConst p.toReal`. -/
theorem norm_fourierTransformLp_real_le_becknerYoungConst {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    ‖fourierTransformLp ℝ p hp₂‖ ≤ becknerYoungConst p.toReal := by
  have hp₀_gt : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top
      (hp₂.trans_lt ENNReal.ofNat_lt_top).ne).mpr hp₁
  exact ContinuousLinearMap.opNorm_le_bound _ (becknerYoungConst_pos hp₀_gt).le fun f ↦
    lp_norm_le_of_eLpNorm_le (becknerYoungConst_pos hp₀_gt).le f _
      (eLpNorm_fourierTransformLp_real_le_becknerYoungConst hp₁ hp₂ f)

/-- **Beckner's sharp 1D Hausdorff–Young inequality for integrable functions**: for `1 < p ≤ 2`
and `f ∈ L^1(ℝ, ℂ)`, `eLpNorm (𝓕 f) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm f p volume`. -/
theorem Integrable.eLpNorm_fourier_real_le_becknerYoungConst {f : ℝ → ℂ} (hf : Integrable f)
    {p : ℝ≥0∞} (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm f p volume := by
  have hp₀_gt : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top
      (hp₂.trans_lt ENNReal.ofNat_lt_top).ne).mpr hp₁
  rcases eq_or_ne (eLpNorm f p volume) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (becknerYoungConst_pos hp₀_gt)).ne']
    exact le_top
  · have hfp : MemLp f p volume := lt_top_iff_ne_top.mpr hfin
    have : Fact (1 ≤ p) := ⟨hp₁.le⟩
    rw [← eLpNorm_congr_ae (fourierTransformLp_eq_fourier_ae hp₂ hf hfp),
      ← eLpNorm_congr_ae hfp.coeFn_toLp]
    exact eLpNorm_fourierTransformLp_real_le_becknerYoungConst hp₁ hp₂ (hfp.toLp f)

end MeasureTheory

namespace SchwartzMap

/-- **Beckner's sharp 1D Hausdorff–Young inequality on Schwartz space**: for `1 < p ≤ 2` and any
`φ : 𝓢(ℝ, ℂ)`, `eLpNorm (𝓕 (φ : ℝ → ℂ)) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm φ p volume`. -/
theorem eLpNorm_fourier_real_le_becknerYoungConst (φ : 𝓢(ℝ, ℂ)) {p : ℝ≥0∞}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 (φ : ℝ → ℂ)) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm φ p volume :=
  φ.integrable.eLpNorm_fourier_real_le_becknerYoungConst hp₁ hp₂

/-- **Gaussian sharpness of Beckner's 1D Hausdorff–Young inequality**: for every `1 < p ≤ 2`,
the centered Gaussian $g(x) = e^{-x^2}$ achieves exact equality in Beckner's sharp inequality. -/
theorem eLpNorm_fourier_gaussian_real_eq_becknerYoungConst {p : ℝ≥0∞} (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 (gaussian (V := ℝ) (b := (1 : ℂ)) zero_lt_one : ℝ → ℂ)) p.conjExponent volume =
      ENNReal.ofReal (becknerYoungConst p.toReal) *
        eLpNorm (gaussian (V := ℝ) (b := (1 : ℂ)) zero_lt_one) p volume := by
  let g : 𝓢(ℝ, ℂ) := gaussian (V := ℝ) (b := (1 : ℂ)) zero_lt_one
  have hp₀_gt : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top
      (hp₂.trans_lt ENNReal.ofNat_lt_top).ne).mpr hp₁
  have hp₀_pos : 0 < p.toReal := zero_lt_one.trans hp₀_gt
  have hconj : p.HolderConjugate p.conjExponent := .conjExponent hp₁.le
  have hq_ne_top : p.conjExponent ≠ ∞ :=
    (ENNReal.HolderConjugate.ne_top_iff_ne_one p.conjExponent p).mpr hp₁.ne'
  have hconj_real : p.toReal.HolderConjugate p.conjExponent.toReal :=
    ENNReal.HolderConjugate.toReal hp₀_gt
  set p₀ : ℝ := p.toReal; set q₀ : ℝ := p.conjExponent.toReal
  have hq₀_pos : 0 < q₀ := hconj_real.symm.pos
  rw [← ofReal_lpNorm (g.memLp p volume),
    ← ofReal_lpNorm (by rw [← fourier_coe]; exact (𝓕 g).memLp p.conjExponent volume),
    lpNorm_eq_integral_norm_rpow_toReal (zero_lt_one.trans hp₁).ne'
      (hp₂.trans_lt ENNReal.ofNat_lt_top).ne g.continuous.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hconj.symm.pos.ne' hq_ne_top
      (by rw [← fourier_coe]; exact (𝓕 g).continuous.aestronglyMeasurable),
    ← ENNReal.ofReal_mul (becknerYoungConst_pos hp₀_gt).le]
  change ENNReal.ofReal ((∫ ξ : ℝ, ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ q₀) ^ q₀⁻¹) =
    ENNReal.ofReal (becknerYoungConst p₀ * (∫ x : ℝ, ‖g x‖ ^ p₀) ^ p₀⁻¹)
  congr 1
  rw [show (fun x : ℝ ↦ ‖g x‖ ^ p₀) = fun x : ℝ ↦ Real.exp (-p₀ * x ^ 2) by
      ext x; dsimp only [g]; rw [gaussian_apply, Complex.norm_exp,
        show (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2).re = -x ^ 2 by
          rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, neg_one_mul, Complex.neg_re,
            Complex.ofReal_re], ← Real.exp_mul]; congr 1; ring,
    integral_gaussian p₀, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * p₀⁻¹ = 1 / (2 * p₀) by ring,
    show (fun ξ : ℝ ↦ ‖𝓕 (g : ℝ → ℂ) ξ‖ ^ q₀) =
        fun ξ : ℝ ↦ Real.pi ^ (q₀ / 2) * Real.exp (-(q₀ * Real.pi ^ 2) * ξ ^ 2) by
      ext ξ; dsimp only [g]
      rw [← fourier_coe, fourier_gaussian_real_apply (E := ℝ) zero_lt_one ξ,
        gaussian_apply, Module.finrank_self, Nat.cast_one, div_one, div_one, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg Real.pi_pos.le _),
        Complex.norm_exp,
        show (-((Real.pi ^ 2 : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2).re = -Real.pi ^ 2 * ξ ^ 2 by
          rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, ← Complex.ofReal_neg,
            ← Complex.ofReal_mul, Complex.ofReal_re],
        Real.mul_rpow (Real.rpow_nonneg Real.pi_pos.le _) (Real.exp_pos _).le,
        ← Real.rpow_mul Real.pi_pos.le, ← Real.exp_mul]; congr 2 <;> ring,
    integral_const_mul, integral_gaussian (q₀ * Real.pi ^ 2),
    Real.mul_rpow (Real.rpow_nonneg Real.pi_pos.le _) (Real.sqrt_nonneg _),
    ← Real.rpow_mul Real.pi_pos.le,
    show Real.sqrt (Real.pi / (q₀ * Real.pi ^ 2)) ^ q₀⁻¹ =
        Real.pi ^ (-(1 / (2 * q₀))) * q₀ ^ (-(1 / (2 * q₀))) by
      rw [(show Real.pi / (q₀ * Real.pi ^ 2) = (Real.pi * q₀)⁻¹ by
          field_simp [Real.pi_ne_zero, hq₀_pos.ne']), Real.sqrt_eq_rpow,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_mul (by positivity), Real.mul_rpow Real.pi_pos.le hq₀_pos.le]
      congr 1 <;> (congr 1; ring), ← mul_assoc, ← Real.rpow_add Real.pi_pos,
    show q₀ / 2 * q₀⁻¹ + -(1 / (2 * q₀)) = 1 / (2 * p₀) by
      have hinv := hconj_real.inv_add_inv_eq_one
      field_simp [hp₀_pos.ne', hq₀_pos.ne'] at hinv ⊢; linear_combination -hinv,
    becknerYoungConst_eq_of_holderConjugate hconj_real, Real.sqrt_eq_rpow,
    Real.div_rpow (Real.rpow_nonneg hp₀_pos.le _) (Real.rpow_nonneg hq₀_pos.le _),
    ← Real.rpow_mul hp₀_pos.le, ← Real.rpow_mul hq₀_pos.le,
    Real.div_rpow Real.pi_pos.le hp₀_pos.le, div_eq_mul_inv (p₀ ^ _), ← Real.rpow_neg hq₀_pos.le,
    div_eq_mul_inv (Real.pi ^ _), ← Real.rpow_neg hp₀_pos.le,
    show Real.pi ^ (1 / (2 * p₀)) * q₀ ^ (-(1 / (2 * q₀))) = Real.pi ^ (1 / (2 * p₀)) *
        ((p₀ ^ (1 / p₀ * (1 / 2)) * p₀ ^ (-(1 / (2 * p₀)))) * q₀ ^ (-(1 / q₀ * (1 / 2)))) by
      rw [← Real.rpow_add hp₀_pos, show 1 / p₀ * (1 / 2) + -(1 / (2 * p₀)) = 0 by ring,
        Real.rpow_zero, one_mul, show 1 / q₀ * (1 / 2) = 1 / (2 * q₀) by ring]]; ring

end SchwartzMap
