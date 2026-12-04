module

public import PaperLib.Analysis.Contour.TiltedLineIntegral
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# One-Dimensional Gaussian Saddle-Point Asymptotics

One-dimensional Gaussian saddle-point expansions with quantitative $O(n^{-3/2})$ remainders on
both $\mathbb{R}$ and the $\pi / 4$-tilted contour $C_{\pi / 4}$, proved from local quadratic
Taylor estimates around $0$ and global exponential growth bounds.

## Main declarations

- `Contour.isBigO_integral_mul_cexp_neg_mul_sq_sub`
- `Contour.isBigO_tiltedLineIntegral_mul_cexp_neg_sq_sub`
- `Contour.isBigO_tiltedLineIntegral_cexp_witness`
-/

public section

namespace Contour

open Complex Filter MeasureTheory
open scoped Real Topology

/-! ### One-Dimensional Gaussian Saddle-Point Expansion -/

private lemma integral_sq_mul_exp_neg_mul_sq {lam : ℝ} (hlam : 0 < lam) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-lam * t ^ 2) =
      lam ^ (-(3 : ℝ) / 2) * ∫ u : ℝ, u ^ 2 * Real.exp (-u ^ 2) := by
  let s : ℝ := Real.sqrt lam
  have hs : 0 < s := Real.sqrt_pos.mpr hlam
  have hscale := Measure.integral_comp_mul_left (fun u : ℝ ↦ u ^ 2 * Real.exp (-u ^ 2)) s
  rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at hscale
  have hrew : (fun t : ℝ ↦ (s * t) ^ 2 * Real.exp (-(s * t) ^ 2)) =
      fun t : ℝ ↦ lam * (t ^ 2 * Real.exp (-lam * t ^ 2)) := by
    ext t; rw [mul_pow, Real.sq_sqrt hlam.le]; ring_nf
  rw [hrew, MeasureTheory.integral_const_mul] at hscale
  have hpow : lam ^ (-(3 : ℝ) / 2) = lam⁻¹ * s⁻¹ := by
    rw [show -(3 : ℝ) / 2 = (-1 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hlam,
      Real.rpow_neg_one, Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow]
  rw [hpow, mul_assoc]
  simpa [← mul_assoc, inv_mul_cancel₀ hlam.ne'] using congrArg (fun x ↦ lam⁻¹ * x) hscale

private lemma exp_neg_le_four_div_sq {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 4 / x ^ 2 := by
  have h1 : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have h2 : (x / 2) ^ 2 ≤ Real.exp x :=
    (pow_le_pow_left₀ (by linarith) h1 2).trans_eq (by rw [sq, ← Real.exp_add]; congr 1; ring)
  rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hx), inv_mul_le_iff₀ (Real.exp_pos x)]
  linarith

private lemma integrable_mul_cexp_neg_mul_sq_of_exp_bound {lam M A : ℝ} (hlam : 0 < lam)
    (hM : 0 ≤ M) {g : ℝ → ℂ} (hg : Continuous g) (hMA : ∀ t : ℝ, ‖g t‖ ≤ M * Real.exp (A * |t|)) :
    Integrable (fun t : ℝ ↦ g t * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq (half_pos hlam)).const_mul
    (M * Real.exp (A ^ 2 / (2 * lam)))).mono'
    (hg.mul (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [norm_mul, norm_cexp_neg_mul_sq, ofReal_re]
  have hsq_comp : A * |t| + -lam * t ^ 2 ≤ A ^ 2 / (2 * lam) + -(lam / 2) * t ^ 2 := by
    have hsq : 0 ≤ (lam / 2) * (|t| - A / lam) ^ 2 := by positivity
    have h1 : (lam / 2) * (|t| - A / lam) ^ 2 =
        (lam / 2) * t ^ 2 - A * |t| + A ^ 2 / (2 * lam) := by
      rw [sub_sq, sq_abs]; field_simp [hlam.ne']
    linarith
  calc ‖g t‖ * Real.exp (-lam * t ^ 2)
      ≤ M * Real.exp (A * |t|) * Real.exp (-lam * t ^ 2) :=
        mul_le_mul_of_nonneg_right (hMA t) (Real.exp_pos _).le
    _ = M * Real.exp (A * |t| + -lam * t ^ 2) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ M * Real.exp (A ^ 2 / (2 * lam) + -(lam / 2) * t ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq_comp) hM
    _ = M * Real.exp (A ^ 2 / (2 * lam)) * Real.exp (-(lam / 2) * t ^ 2) := by
        rw [Real.exp_add, mul_assoc]

private lemma integral_add_mul_cexp_neg_mul_sq {lam : ℝ} (hlam : 0 < lam) (a b : ℂ) :
    ∫ t : ℝ, (a + b * (t : ℂ)) * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2) =
      (Real.sqrt (Real.pi / lam) : ℂ) * a := by
  have hlam_re : 0 < (lam : ℂ).re := by simpa using hlam
  have h0 : Integrable (fun t : ℝ ↦ a * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)) :=
    (integrable_cexp_neg_mul_sq hlam_re).const_mul a
  have h1 : Integrable (fun t : ℝ ↦ b * (t : ℂ) * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)) := by
    simpa [mul_assoc] using (integrable_mul_cexp_neg_mul_sq hlam_re).const_mul b
  have hodd : ∫ t : ℝ, b * (t : ℂ) * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2) = 0 := by
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun t : ℝ ↦ b * (t : ℂ) * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)) volume
    have hpt : (fun t : ℝ ↦ b * ((-t : ℝ) : ℂ) * Complex.exp (-(lam : ℂ) * ((-t : ℝ) : ℂ) ^ 2)) =
        fun t : ℝ ↦ -(b * (t : ℂ) * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)) := by
      ext t; push_cast; ring_nf
    rw [hpt, MeasureTheory.integral_neg] at hneg
    exact (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by linear_combination -hneg)).resolve_left
      two_ne_zero
  have heven : ∫ t : ℝ, a * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2) =
      (Real.sqrt (Real.pi / lam) : ℂ) * a := by
    rw [MeasureTheory.integral_const_mul, integral_gaussian_complex hlam_re, mul_comm,
      ← ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_pos Real.pi_pos hlam).le]
    push_cast; rfl
  simp_rw [add_mul]
  rw [MeasureTheory.integral_add h0 h1, heven, hodd, add_zero]

/-- One-dimensional Gaussian saddle-point expansion on $\mathbb{R}$ with quantitative $O(n^{-3/2})$
remainder: for $c > 0$ and continuous $g \colon \mathbb{R} \to \mathbb{C}$ satisfying a local
second-order Taylor bound near $0$ and a global exponential growth bound,
$\int_{\mathbb{R}} g(t)\,\mathrm{e}^{-c n t^2}\,\mathrm{d}t - \sqrt{\pi / (c n)}\,g(0) =
O(n^{-3/2})$ as $n \to \infty$. -/
theorem isBigO_integral_mul_cexp_neg_mul_sq_sub {c : ℝ} (hc : 0 < c) {g : ℝ → ℂ}
    (hg_cont : Continuous g)
    (htaylor : ∃ (b : ℂ) (K δ : ℝ), 0 < δ ∧
      ∀ t : ℝ, |t| ≤ δ → ‖g t - (g 0 + b * (t : ℂ))‖ ≤ K * t ^ 2)
    (hbound : ∃ M A : ℝ, ∀ t : ℝ, ‖g t‖ ≤ M * Real.exp (A * |t|)) :
    (fun n : ℕ ↦ (∫ t : ℝ, g t * Complex.exp (-((c : ℂ) * (n : ℂ) * (t : ℂ) ^ 2))) -
      (Real.sqrt (Real.pi / (c * (n : ℝ))) : ℂ) * g 0) =O[Filter.atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ (-(3 : ℝ) / 2))) := by
  obtain ⟨b, K, δ, hδ, hK⟩ := htaylor
  obtain ⟨M, A, hMA⟩ := hbound
  have hM_nonneg : 0 ≤ M := by
    have h0 := hMA 0; simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg (g 0)).trans h0
  let K' : ℝ := max K 0
  let A₁ : ℝ := max (max A 0) 1
  let Cg : ℝ := M + ‖g 0‖ + ‖b‖
  have hA_le : A ≤ A₁ := le_trans (le_max_left A 0) (le_max_left _ 1)
  have hCg_nonneg : 0 ≤ Cg := by positivity
  have hglobal : ∀ t : ℝ, ‖g t - (g 0 + b * (t : ℂ))‖ ≤ Cg * Real.exp (A₁ * |t|) := fun t ↦ by
    have h1 : ‖g t‖ ≤ M * Real.exp (A₁ * |t|) :=
      (hMA t).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA_le (abs_nonneg t))) hM_nonneg)
    have h2 : 1 ≤ Real.exp (A₁ * |t|) :=
      Real.one_le_exp (mul_nonneg (by linarith [le_max_right (max A 0) 1]) (abs_nonneg t))
    have h3 : |t| ≤ Real.exp (A₁ * |t|) := by
      have : |t| ≤ A₁ * |t| := by nlinarith [le_max_right (max A 0) 1, abs_nonneg t]
      linarith [Real.add_one_le_exp (A₁ * |t|)]
    calc ‖g t - (g 0 + b * (t : ℂ))‖
        ≤ ‖g t‖ + (‖g 0‖ + ‖b * (t : ℂ)‖) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ = ‖g t‖ + (‖g 0‖ + ‖b‖ * |t|) := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ M * Real.exp (A₁ * |t|) + (‖g 0‖ * Real.exp (A₁ * |t|) + ‖b‖ * Real.exp (A₁ * |t|)) :=
          add_le_add h1 (add_le_add (by simpa using mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left h3 (norm_nonneg b)))
      _ = Cg * Real.exp (A₁ * |t|) := by simp only [Cg]; ring
  let C₂ : ℝ := ∫ u : ℝ, u ^ 2 * Real.exp (-u ^ 2)
  let C₀ : ℝ := ∫ u : ℝ, Real.exp (-u ^ 2)
  let α : ℝ := c * δ ^ 2 / 4
  have hα : 0 < α := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (max (2 * A₁ / δ) 4 / c))
  rw [Asymptotics.isBigO_iff]
  refine ⟨K' * c ^ (-(3 : ℝ) / 2) * C₂ + Cg * (4 / α ^ 2) * C₀, ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) :=
    ((le_max_left _ _).trans_lt hN₀).le.trans (by exact_mod_cast hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_ge1
  let lam : ℝ := c * (n : ℝ)
  have hlam : 0 < lam := mul_pos hc hn_pos
  have hlam_ge : max (2 * A₁ / δ) 4 ≤ lam := by
    have hN_le : max (2 * A₁ / δ) 4 / c ≤ (n : ℝ) :=
      ((le_max_right _ _).trans_lt hN₀).le.trans (by exact_mod_cast hn)
    have := (div_le_iff₀ hc).mp hN_le
    linarith [mul_comm (n : ℝ) c]
  have hlam_cast : ∀ t : ℝ, -((c : ℂ) * (n : ℂ) * (t : ℂ) ^ 2) = -(lam : ℂ) * (t : ℂ) ^ 2 :=
    fun t ↦ by simp only [lam]; push_cast; ring
  simp_rw [hlam_cast]
  have hint_g : Integrable (fun t : ℝ ↦ g t * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)) :=
    integrable_mul_cexp_neg_mul_sq_of_exp_bound hlam hM_nonneg hg_cont hMA
  have hint_lin : Integrable (fun t : ℝ ↦
      (g 0 + b * (t : ℂ)) * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)) := by
    have hlam_re : 0 < (lam : ℂ).re := by simpa using hlam
    refine (((integrable_cexp_neg_mul_sq hlam_re).const_mul (g 0)).add
      ((integrable_mul_cexp_neg_mul_sq hlam_re).const_mul b)).congr (ae_of_all _ fun t ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  have hdiff_eq : (∫ t : ℝ, g t * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)) -
        (Real.sqrt (Real.pi / lam) : ℂ) * g 0 =
      ∫ t : ℝ, (g t - (g 0 + b * (t : ℂ))) * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2) := by
    rw [← integral_add_mul_cexp_neg_mul_sq hlam (g 0) b,
      ← MeasureTheory.integral_sub hint_g hint_lin]
    exact MeasureTheory.integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; ring)
  have h1_int : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-lam * t ^ 2)) := by
    simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hlam (s := 2) (by norm_num)
  have h2_int : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have hpt_le : ∀ t : ℝ,
      ‖(g t - (g 0 + b * (t : ℂ))) * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)‖ ≤
        K' * (t ^ 2 * Real.exp (-lam * t ^ 2)) +
          Cg * Real.exp (-(lam / 4) * δ ^ 2) * Real.exp (-t ^ 2) := fun t ↦ by
    rw [norm_mul, norm_cexp_neg_mul_sq, ofReal_re]
    by_cases ht : |t| ≤ δ
    · have h1 := (hK t ht).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (sq_nonneg t))
      exact ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (by ring)).trans
        (le_add_of_nonneg_right (by positivity))
    · push Not at ht
      have hAδ : A₁ ≤ (lam / 2) * δ := by
        have := (div_le_iff₀ hδ).mp ((le_max_left _ _).trans hlam_ge); linarith
      have hA_sq : A₁ * |t| ≤ (lam / 2) * t ^ 2 := by
        calc A₁ * |t| ≤ ((lam / 2) * δ) * |t| := mul_le_mul_of_nonneg_right hAδ (abs_nonneg t)
          _ ≤ ((lam / 2) * |t|) * |t| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.le (by positivity))
                (abs_nonneg t)
          _ = (lam / 2) * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
      have hexp_ineq : A₁ * |t| + -lam * t ^ 2 ≤ -(lam / 4) * δ ^ 2 + -t ^ 2 := by
        have hlam4 : 4 ≤ lam := (le_max_right _ _).trans hlam_ge
        have htsq : δ ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
        nlinarith
      have h2 : ‖g t - (g 0 + b * (t : ℂ))‖ * Real.exp (-lam * t ^ 2) ≤
          Cg * Real.exp (-(lam / 4) * δ ^ 2) * Real.exp (-t ^ 2) :=
        ((mul_le_mul_of_nonneg_right (hglobal t) (Real.exp_pos _).le).trans_eq
          (by rw [mul_assoc, ← Real.exp_add])).trans
          ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ineq) hCg_nonneg).trans_eq
            (by rw [Real.exp_add, mul_assoc]))
      exact h2.trans (le_add_of_nonneg_left (by positivity))
  have hnorm_le : ‖∫ t : ℝ, (g t - (g 0 + b * (t : ℂ))) *
        Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)‖ ≤
      K' * (lam ^ (-(3 : ℝ) / 2) * C₂) + Cg * Real.exp (-(lam / 4) * δ ^ 2) * C₀ := by
    calc ‖∫ t : ℝ, (g t - (g 0 + b * (t : ℂ))) * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)‖
        ≤ ∫ t : ℝ, ‖(g t - (g 0 + b * (t : ℂ))) * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (K' * (t ^ 2 * Real.exp (-lam * t ^ 2)) +
            Cg * Real.exp (-(lam / 4) * δ ^ 2) * Real.exp (-t ^ 2)) :=
          MeasureTheory.integral_mono ((hint_g.sub hint_lin).norm.congr (ae_of_all _ fun t ↦ by
            dsimp only [Pi.sub_apply]; rw [← sub_mul]))
            ((h1_int.const_mul K').add (h2_int.const_mul _)) hpt_le
      _ = K' * (lam ^ (-(3 : ℝ) / 2) * C₂) + Cg * Real.exp (-(lam / 4) * δ ^ 2) * C₀ := by
          rw [MeasureTheory.integral_add (h1_int.const_mul K') (h2_int.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            integral_sq_mul_exp_neg_mul_sq hlam]
  have hexp_tail : Real.exp (-(lam / 4) * δ ^ 2) ≤ (4 / α ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [show -(lam / 4) * δ ^ 2 = -(α * (n : ℝ)) by simp only [lam, α]; ring]
    have h2 : 4 / (α * (n : ℝ)) ^ 2 = (4 / α ^ 2) * (n : ℝ) ^ (-2 : ℝ) := by
      rw [mul_pow, Real.rpow_neg hn_pos.le, Real.rpow_two]; field_simp [hα.ne', hn_pos.ne']
    exact (exp_neg_le_four_div_sq (mul_pos hα hn_pos)).trans
      (h2.le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) (by positivity)))
  have hC₀_nonneg : 0 ≤ C₀ := MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [hdiff_eq, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  calc ‖∫ t : ℝ, (g t - (g 0 + b * (t : ℂ))) * Complex.exp (-(lam : ℂ) * (t : ℂ) ^ 2)‖
      ≤ K' * (lam ^ (-(3 : ℝ) / 2) * C₂) + Cg * Real.exp (-(lam / 4) * δ ^ 2) * C₀ := hnorm_le
    _ ≤ K' * (c ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ (-(3 : ℝ) / 2) * C₂) +
          Cg * ((4 / α ^ 2) * (n : ℝ) ^ (-(3 : ℝ) / 2)) * C₀ := by
        rw [show lam ^ (-(3 : ℝ) / 2) = c ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ (-(3 : ℝ) / 2) from
          Real.mul_rpow hc.le hn_pos.le]
        gcongr
    _ = (K' * c ^ (-(3 : ℝ) / 2) * C₂ + Cg * (4 / α ^ 2) * C₀) * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
        ring

private lemma exists_quadratic_taylor_bound_of_analyticAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ (b : ℂ) (K δ : ℝ), 0 < δ ∧
      ∀ z : ℂ, ‖z‖ ≤ δ → ‖f z - (f 0 + b * z)‖ ≤ K * ‖z‖ ^ 2 := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Complex.analyticAt_iff_eventually_differentiableAt.mp hf)
  have hmem : Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  have hdiff₂ : DifferentiableOn ℂ (dslope (dslope f 0) 0) (Metric.ball 0 r) :=
    (Complex.differentiableOn_dslope hmem).mpr
      ((Complex.differentiableOn_dslope hmem).mpr fun z hz ↦ (hball hz).differentiableWithinAt)
  let δ : ℝ := r / 2
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) δ).exists_bound_of_continuousOn
    (hdiff₂.continuousOn.mono (Metric.closedBall_subset_ball (half_lt_self hr)))
  refine ⟨dslope f 0 0, K, δ, half_pos hr, fun z hz ↦ ?_⟩
  have hident : f z - (f 0 + dslope f 0 0 * z) = z ^ 2 * dslope (dslope f 0) 0 z := by
    have h1 := sub_smul_dslope f 0 z
    have h2 := sub_smul_dslope (dslope f 0) 0 z
    simp only [sub_zero, smul_eq_mul] at h1 h2
    linear_combination -h1 - z * h2
  rw [hident, norm_mul, norm_pow, mul_comm (‖z‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right
    (hK z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)) (sq_nonneg ‖z‖)

/-- Tilted-line one-dimensional Gaussian saddle-point expansion with quantitative $O(n^{-3/2})$
remainder: for $c > 0$ and $f \colon \mathbb{C} \to \mathbb{C}$ analytic at $0$, continuous along
$C_{\pi / 4}$, and of at most exponential growth there,
$\int_{C_{\pi/4}} f(z)\,\exp(-n z^2 / (c \pi \mathrm{i}))\,\mathrm{d}z -
\sqrt{c \pi^2 / n}\,\mathrm{e}^{\mathrm{i}\pi / 4} f(0) = O(n^{-3/2})$ as $n \to \infty$. -/
theorem isBigO_tiltedLineIntegral_mul_cexp_neg_sq_sub {c : ℝ} (hc : 0 < c) {f : ℂ → ℂ}
    (hf_an : AnalyticAt ℂ f 0)
    (hf_cont : Continuous (fun t : ℝ ↦ f ((t : ℂ) * tiltedDir (Real.pi / 4))))
    (hbound : ∃ M A : ℝ, ∀ t : ℝ,
      ‖f ((t : ℂ) * tiltedDir (Real.pi / 4))‖ ≤ M * Real.exp (A * |t|)) :
    (fun n : ℕ ↦ tiltedLineIntegral (Real.pi / 4) 0
        (fun z ↦ f z * Complex.exp (-(n : ℂ) * z ^ 2 / ((c : ℂ) * Real.pi * Complex.I))) -
      (Real.sqrt ((c : ℝ) * Real.pi ^ 2 / (n : ℝ)) : ℂ) *
        Complex.exp (Real.pi * Complex.I / 4) * f 0) =O[Filter.atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ (-(3 : ℝ) / 2))) := by
  let g : ℝ → ℂ := fun t ↦ f ((t : ℂ) * tiltedDir (Real.pi / 4))
  let c' : ℝ := (c * Real.pi)⁻¹
  have hc' : 0 < c' := inv_pos.mpr (mul_pos hc Real.pi_pos)
  obtain ⟨b, K, δ, hδ, hK⟩ := exists_quadratic_taylor_bound_of_analyticAt hf_an
  have htaylor : ∃ (b' : ℂ) (K' δ' : ℝ), 0 < δ' ∧
      ∀ t : ℝ, |t| ≤ δ' → ‖g t - (g 0 + b' * (t : ℂ))‖ ≤ K' * t ^ 2 := by
    refine ⟨b * tiltedDir (Real.pi / 4), K, δ, hδ, fun t ht ↦ ?_⟩
    have hnorm_z : ‖(t : ℂ) * tiltedDir (Real.pi / 4)‖ = |t| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_tiltedDir, mul_one]
    have h1 := hK ((t : ℂ) * tiltedDir (Real.pi / 4)) (by rwa [hnorm_z])
    rw [hnorm_z, sq_abs] at h1
    simpa only [g, ofReal_zero, zero_mul, mul_assoc, mul_comm (tiltedDir (Real.pi / 4))] using h1
  have hscaled := (isBigO_integral_mul_cexp_neg_mul_sq_sub hc' hf_cont htaylor
    hbound).const_mul_left (tiltedDir (Real.pi / 4))
  have hfun_eq : (fun n : ℕ ↦ tiltedDir (Real.pi / 4) *
      ((∫ t : ℝ, g t * Complex.exp (-((c' : ℂ) * (n : ℂ) * (t : ℂ) ^ 2))) -
        (Real.sqrt (Real.pi / (c' * (n : ℝ))) : ℂ) * g 0)) =
      fun n : ℕ ↦ tiltedLineIntegral (Real.pi / 4) 0
        (fun z ↦ f z * Complex.exp (-(n : ℂ) * z ^ 2 / ((c : ℂ) * Real.pi * Complex.I))) -
      (Real.sqrt ((c : ℝ) * Real.pi ^ 2 / (n : ℝ)) : ℂ) *
        Complex.exp (Real.pi * Complex.I / 4) * f 0 := by
    ext n
    have hdir : tiltedDir (Real.pi / 4) = Complex.exp (Real.pi * Complex.I / 4) := by
      rw [tiltedDir_def]; congr 1; push_cast; ring
    have hsqrt_arg : Real.pi / (c' * (n : ℝ)) = c * Real.pi ^ 2 / (n : ℝ) := by
      simp only [c']; field_simp [hc.ne', Real.pi_ne_zero]
    have hint_eq : tiltedLineIntegral (Real.pi / 4) 0
        (fun z ↦ f z * Complex.exp (-(n : ℂ) * z ^ 2 / ((c : ℂ) * Real.pi * Complex.I))) =
        tiltedDir (Real.pi / 4) *
          ∫ t : ℝ, g t * Complex.exp (-((c' : ℂ) * (n : ℂ) * (t : ℂ) ^ 2)) := by
      rw [tiltedLineIntegral_def, MeasureTheory.integral_mul_const, mul_comm]; congr 1
      refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only [g]; simp only [ofReal_zero, zero_mul, add_zero]; congr 2
      rw [mul_pow, tiltedDir_pi_div_four_sq]; simp only [c']; push_cast
      field_simp [hc.ne', Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hint_eq, hsqrt_arg, mul_sub]
    simp only [g, ofReal_zero, zero_mul, hdir]; ring
  rwa [hfun_eq] at hscaled

/-- Nontrivial positive witness for `Contour.isBigO_tiltedLineIntegral_mul_cexp_neg_sq_sub` with
$f(z) = \mathrm{e}^z$ and $c = 1$. -/
theorem isBigO_tiltedLineIntegral_cexp_witness :
    (fun n : ℕ ↦ tiltedLineIntegral (Real.pi / 4) 0
        (fun z ↦ Complex.exp z * Complex.exp (-(n : ℂ) * z ^ 2 / (Real.pi * Complex.I))) -
      (Real.sqrt (Real.pi ^ 2 / (n : ℝ)) : ℂ) * Complex.exp (Real.pi * Complex.I / 4)) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ (-(3 : ℝ) / 2))) := by
  simpa using isBigO_tiltedLineIntegral_mul_cexp_neg_sq_sub (c := 1) zero_lt_one
    (f := Complex.exp) (Complex.differentiable_exp.analyticAt 0) (by fun_prop)
    ⟨1, 1, fun t ↦ by
      rw [Complex.norm_exp, one_mul, one_mul]
      refine Real.exp_le_exp.mpr ?_
      have hre : ((t : ℂ) * tiltedDir (Real.pi / 4)).re = t * Real.cos (Real.pi / 4) := by
        simp [tiltedDir_re]
      rw [hre]
      exact (le_abs_self _).trans ((abs_mul _ _).le.trans
        ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg t)).trans_eq (mul_one _)))⟩

end Contour
