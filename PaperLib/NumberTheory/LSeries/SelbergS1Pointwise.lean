/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LSeries.CubicPerron

import all PaperLib.NumberTheory.LSeries.CubicPerron
import all PaperLib.NumberTheory.LSeries.TruncatedPerronHadamard

/-!
# Pointwise Critical-Strip Zero-Absorption Bound for `S₁(t)`

Combining `exists_cubic_perron_logDeriv_diff` from `CubicPerron` with Selberg's local abscissa
`selbergLocalSigma` (`|t - Im ρ| > x ^ (6 * |Re ρ - 1/2|) / log x` for inactive zeros) absorbs
both active and inactive zeros directly into `selbergZeroWeight` with zero off-critical zero
remainder (`exists_pointwise_strip_cubic_logDeriv_bound`).

## Main results

- `PaperLib.LSeries.exists_pointwise_strip_cubic_logDeriv_bound`: pointwise critical-strip bound
  with zero off-critical zero remainder.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155, §§6–7 (Lemma 14 and Theorem 7).
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, §14.22.
-/

public section

open ArithmeticFunction Complex Filter Finset MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace PaperLib.LSeries

private lemma exp_sixteen_bounds {x : ℝ} (hx : Real.exp 16 ≤ x) :
    16 ≤ Real.log x ∧ 0 < Real.log x ∧ 2 ≤ x ∧ 0 < x ∧ (34 : ℝ) ≤ Real.exp 4 := by
  have hlogx : 16 ≤ Real.log x :=
    (Real.log_exp 16).symm.le.trans (Real.log_le_log (Real.exp_pos 16) hx)
  have hx2 : 2 ≤ x := le_trans (by
    have : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    exact this.trans (Real.exp_le_exp.mpr (by norm_num))) hx
  have hexp4 : (34 : ℝ) ≤ Real.exp 4 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 6
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  exact ⟨hlogx, by linarith, hx2, by linarith, hexp4⟩

private lemma localSigma_pos_bounds {T x : ℝ} (hx_exp : Real.exp 16 ≤ x) (t : ℝ) :
    0 < selbergLocalSigma T x t - 1 / 2 ∧
      8 / Real.log x ≤ selbergLocalSigma T x t - 1 / 2 ∧
      1 / 2 < selbergLocalSigma T x t ∧
      selbergLocalSigma T x t < 3 / 2 ∧
      1 / 2 + (4 / 3 : ℝ) * (selbergLocalSigma T x t - 1 / 2) < 2 := by
  obtain ⟨_, hlog_pos, _, _, _⟩ := exp_sixteen_bounds hx_exp
  obtain ⟨hlb, hlt, hσ₂⟩ := selbergLocalSigma_bounds (T := T) hx_exp t
  have hu_lb : 8 / Real.log x ≤ selbergLocalSigma T x t - 1 / 2 := by linarith
  have hu_pos : 0 < selbergLocalSigma T x t - 1 / 2 :=
    lt_of_lt_of_le (div_pos (by norm_num) hlog_pos) hu_lb
  exact ⟨hu_pos, hu_lb, by linarith, hlt, hσ₂⟩

private lemma zero_sep_of_avoid {T x t : ℝ} (hx_exp : Real.exp 16 ≤ x)
    (havoid : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) :
    ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
      t - ρ.im ≠ 0 ∧
        (|ρ.re - 1 / 2| ≤ (selbergLocalSigma T x t - 1 / 2) / 2 ∨
          (7 * (selbergLocalSigma T x t - 1 / 2) < |t - ρ.im| ∧
            15 * |ρ.re - 1 / 2| < |t - ρ.im|)) := by
  intro ρ hρ
  have hne : t - ρ.im ≠ 0 := fun h0 ↦
    havoid ρ (RiemannZeta.mem_zetaZerosInBox.mp hρ).1 (sub_eq_zero.mp h0).symm
  refine ⟨hne, ?_⟩
  by_cases hle : |ρ.re - 1 / 2| ≤ (selbergLocalSigma T x t - 1 / 2) / 2
  · exact Or.inl hle
  · push Not at hle
    obtain ⟨_, h15, h7⟩ := abs_im_sub_gt_of_dist_gt_half hx_exp hρ hle
    exact Or.inr ⟨h7, h15⟩

private lemma continuous_re_neg_logDeriv_zeta_horiz {t : ℝ} (ht : 1 ≤ t)
    (hζ_nz : ∀ σ : ℝ, riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0) :
    Continuous (fun σ : ℝ ↦ (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re) := by
  refine Complex.continuous_re.comp (Continuous.neg ?_)
  rw [continuous_iff_continuousAt]
  intro σ
  have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have han : AnalyticAt ℂ riemannZeta ((σ : ℂ) + (t : ℂ) * I) :=
    (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) _ hne1
  have hld : ContinuousAt (logDeriv riemannZeta) ((σ : ℂ) + (t : ℂ) * I) :=
    han.deriv.continuousAt.div han.continuousAt (hζ_nz σ)
  have hg : Continuous (fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I) := by fun_prop
  exact ContinuousAt.comp (g := logDeriv riemannZeta)
    (f := fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I) hld hg.continuousAt

private lemma continuous_re_cubicDirichletPoly_horiz (x t : ℝ) :
    Continuous (fun σ : ℝ ↦
      (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
        ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
          (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re) := by
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun n hn ↦ ?_)
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hn_c)) fun σ ↦ ?_
  rw [Complex.cpow_def_of_ne_zero hn_c]
  exact Complex.exp_ne_zero _

private lemma norm_cubicPerronZeroNumer_le_six_mul {x B : ℝ} {z : ℂ}
    (h3 : ‖(x : ℂ) ^ ((3 : ℂ) * z)‖ ≤ B)
    (h2 : ‖(x : ℂ) ^ ((2 : ℂ) * z)‖ ≤ B)
    (h32 : ‖(x : ℂ) ^ ((3 / 2 : ℂ) * z)‖ ≤ B)
    (h1 : ‖(x : ℂ) ^ z‖ ≤ B) :
    ‖cubicPerronZeroNumer x z‖ ≤ 6 * B := by
  dsimp [cubicPerronZeroNumer]
  have ha := norm_add_le
    ((x : ℂ) ^ ((3 : ℂ) * z) - (x : ℂ) ^ ((2 : ℂ) * z) - 2 * (x : ℂ) ^ ((3 / 2 : ℂ) * z))
    (2 * (x : ℂ) ^ z)
  have hb := norm_sub_le
    ((x : ℂ) ^ ((3 : ℂ) * z) - (x : ℂ) ^ ((2 : ℂ) * z))
    (2 * (x : ℂ) ^ ((3 / 2 : ℂ) * z))
  have hc := norm_sub_le ((x : ℂ) ^ ((3 : ℂ) * z)) ((x : ℂ) ^ ((2 : ℂ) * z))
  rw [norm_mul, Complex.norm_ofNat] at ha hb
  linarith

private lemma norm_cubicPerronZeroNumer_le_of_re_nonpos {x : ℝ} (hx : 1 ≤ x) {z : ℂ}
    (hz : z.re ≤ 0) :
    ‖cubicPerronZeroNumer x z‖ ≤ 6 * x ^ z.re := by
  have hx_pos : 0 < x := by linarith
  have hc : ∀ (c : ℝ), 1 ≤ c → ‖(x : ℂ) ^ ((c : ℂ) * z)‖ ≤ x ^ z.re := fun c hc1 ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact Real.rpow_le_rpow_of_exponent_le hx (by nlinarith [hc1, hz])
  exact norm_cubicPerronZeroNumer_le_six_mul
    (by simpa using hc 3 (by norm_num))
    (by simpa using hc 2 (by norm_num))
    (by simpa using hc (3 / 2) (by norm_num))
    (by simpa using hc 1 le_rfl)

private lemma norm_cubicPerronZeroNumer_bad_le {x σ : ℝ} (hx : 1 ≤ x) (hσ : 1 / 2 ≤ σ)
    (ρ : ℂ) (t : ℝ) :
    ‖cubicPerronZeroNumer x (ρ - ((σ : ℂ) + (t : ℂ) * I))‖ ≤
      6 * x ^ (3 * |ρ.re - 1 / 2|) * x ^ (-(σ - 1 / 2)) := by
  have hx_pos : 0 < x := by linarith
  set z : ℂ := ρ - ((σ : ℂ) + (t : ℂ) * I)
  have hz_re : z.re ≤ |ρ.re - 1 / 2| - (σ - 1 / 2) := by
    have : z.re = ρ.re - σ := by simp [z]
    linarith [le_abs_self (ρ.re - 1 / 2)]
  have hc : ∀ (c : ℝ), 1 ≤ c → c ≤ 3 →
      ‖(x : ℂ) ^ ((c : ℂ) * z)‖ ≤ x ^ (3 * |ρ.re - 1 / 2|) * x ^ (-(σ - 1 / 2)) :=
    fun c hc1 hc3 ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← Real.rpow_add hx_pos]
      refine Real.rpow_le_rpow_of_exponent_le hx ?_
      have hd_nn : 0 ≤ |ρ.re - 1 / 2| := abs_nonneg _
      have hu_nn : 0 ≤ σ - 1 / 2 := by linarith
      nlinarith [hz_re, hc1, hc3, hd_nn, hu_nn]
  rw [mul_assoc]
  exact norm_cubicPerronZeroNumer_le_six_mul
    (by simpa only [Complex.ofReal_ofNat] using hc 3 (by norm_num) (by norm_num))
    (by simpa only [Complex.ofReal_ofNat] using hc 2 (by norm_num) (by norm_num))
    (by simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      hc (3 / 2) (by norm_num) (by norm_num))
    (by simpa only [Complex.ofReal_one, one_mul] using hc 1 le_rfl (by norm_num))

private lemma norm_cubic_zero_kernel_inactive_le {T x t σ : ℝ} (hx_exp : Real.exp 16 ≤ x)
    (hσ : 1 / 2 ≤ σ) {ρ : ℂ} (hρ : ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T))
    (hd_gt : (selbergLocalSigma T x t - 1 / 2) / 2 < |ρ.re - 1 / 2|) :
    ‖((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
        (cubicPerronZeroNumer x (ρ - ((σ : ℂ) + (t : ℂ) * I)) /
          (ρ - ((σ : ℂ) + (t : ℂ) * I)) ^ 3)‖ ≤
      (1 / 200 : ℝ) * (1 / Real.log x) * x ^ (-(σ - 1 / 2)) / (t - ρ.im) ^ 2 := by
  obtain ⟨_, hlog_pos, _, hx_pos, hexp4⟩ := exp_sixteen_bounds hx_exp
  obtain ⟨_, hu₁_lb, _, _, _⟩ := localSigma_pos_bounds (T := T) hx_exp t
  obtain ⟨hsep, _, _⟩ := abs_im_sub_gt_of_dist_gt_half hx_exp hρ hd_gt
  set d : ℝ := |ρ.re - 1 / 2|
  set z : ℂ := ρ - ((σ : ℂ) + (t : ℂ) * I)
  have hd_gt4 : 4 / Real.log x < d :=
    calc (4 : ℝ) / Real.log x = (8 / Real.log x) / 2 := by ring
      _ ≤ (selbergLocalSigma T x t - 1 / 2) / 2 := by linarith
      _ < d := hd_gt
  have hsep_pos : 0 < x ^ (6 * d) / Real.log x := by positivity
  have hΔ_pos : 0 < |t - ρ.im| := hsep_pos.trans hsep
  have hΔ2_pos : 0 < (t - ρ.im) ^ 2 := by rw [← sq_abs]; positivity
  have hz_im : |t - ρ.im| ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    have him : z.im = -(t - ρ.im) := by simp [z]
    rwa [him, abs_neg] at h
  have hz_cube : (x ^ (6 * d) / Real.log x) * (t - ρ.im) ^ 2 ≤ ‖z‖ ^ 3 := by
    have hsq : (t - ρ.im) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hz_im 2
    calc (x ^ (6 * d) / Real.log x) * (t - ρ.im) ^ 2
        ≤ ‖z‖ * ‖z‖ ^ 2 := mul_le_mul (hsep.le.trans hz_im) hsq hΔ2_pos.le (norm_nonneg _)
      _ = ‖z‖ ^ 3 := by ring
  have hnum_bd := norm_cubicPerronZeroNumer_bad_le
    (le_trans (by linarith [Real.exp_pos 16] : (1 : ℝ) ≤ 2) (exp_sixteen_bounds hx_exp).2.2.1)
    hσ ρ t
  have hx_decay : x ^ (-(3 * d)) ≤ 1 / 1000 := by
    have h3d_log : 12 < 3 * d * Real.log x := by
      have := (div_lt_iff₀ hlog_pos).mp hd_gt4
      linarith
    have hexp12 : (1000 : ℝ) ≤ Real.exp 12 := by
      have hp3 : (34 : ℝ) ^ 3 ≤ (Real.exp 4) ^ 3 := pow_le_pow_left₀ (by norm_num) hexp4 3
      rw [← Real.exp_nat_mul] at hp3
      norm_num at hp3
      linarith
    rw [Real.rpow_def_of_pos hx_pos]
    calc Real.exp (Real.log x * -(3 * d))
        ≤ Real.exp (-12) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / Real.exp 12 := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hexp12
  have hx_ratio : x ^ (3 * d) / x ^ (6 * d) = x ^ (-(3 * d)) := by
    rw [← Real.rpow_sub hx_pos]
    congr 1; ring
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_div, norm_pow]
  calc (4 / (5 * (Real.log x) ^ 2)) * (‖cubicPerronZeroNumer x z‖ / ‖z‖ ^ 3)
      ≤ (4 / (5 * (Real.log x) ^ 2)) *
          ((6 * x ^ (3 * d) * x ^ (-(σ - 1 / 2))) /
            ((x ^ (6 * d) / Real.log x) * (t - ρ.im) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ (by positivity) hnum_bd (by positivity) hz_cube)
          (by positivity)
    _ = (24 / 5 : ℝ) * (x ^ (3 * d) / x ^ (6 * d)) *
          ((1 / Real.log x) * x ^ (-(σ - 1 / 2)) / (t - ρ.im) ^ 2) := by
        field_simp [hlog_pos.ne', (Real.rpow_pos_of_pos hx_pos (6 * d)).ne', hΔ2_pos.ne']
        ring
    _ = (24 / 5 : ℝ) * x ^ (-(3 * d)) *
          ((1 / Real.log x) * x ^ (-(σ - 1 / 2)) / (t - ρ.im) ^ 2) := by rw [hx_ratio]
    _ ≤ (24 / 5 : ℝ) * (1 / 1000) *
          ((1 / Real.log x) * x ^ (-(σ - 1 / 2)) / (t - ρ.im) ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx_decay (by norm_num)) (by positivity)
    _ = (24 / 5000 : ℝ) * ((1 / Real.log x) * x ^ (-(σ - 1 / 2)) / (t - ρ.im) ^ 2) := by ring
    _ ≤ (1 / 200 : ℝ) * ((1 / Real.log x) * x ^ (-(σ - 1 / 2)) / (t - ρ.im) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (1 / 200 : ℝ) * (1 / Real.log x) * x ^ (-(σ - 1 / 2)) / (t - ρ.im) ^ 2 := by ring

private lemma selbergZeroWeight_cubic_sum_le {C_p C_h T x t : ℝ}
    (hx_exp : Real.exp 16 ≤ x) (ht_lo : T ≤ t) (ht_hi : t ≤ 2 * T)
    (havoid : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t)
    (hperron : ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 2 → T - 1 ≤ s.im → s.im ≤ 2 * T + 1 →
      riemannZeta s ≠ 0 →
      ‖(-logDeriv riemannZeta s) -
          (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
            ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
              (n : ℂ) ^ s) -
          ((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
            ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
              (RiemannZeta.zetaZeroOrder ρ : ℂ) *
                cubicPerronZeroNumer x (ρ - s) / (ρ - s) ^ 3‖ ≤
        C_p / Real.log x)
    (hhad : ∀ σ : ℝ, σ ∈ Set.Ioc (1 / 2) 2 → riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 →
      |-(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re +
          (1 / 2 : ℝ) * ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im)| ≤
        C_h * Real.log T) :
    ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) *
          selbergZeroWeight (selbergLocalSigma T x t - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im) ≤
      16 * (C_p / Real.log x + C_h * Real.log T +
        x ^ (6 * (selbergLocalSigma T x t - 1 / 2)) *
          (∑' k : ℕ, (1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖)) := by
  obtain ⟨_, hlog_pos, hx2, hx_pos, hexp4⟩ := exp_sixteen_bounds hx_exp
  obtain ⟨hu₁_pos, hu₁_lb, hσ₁_gt, hσ₁_lt, _⟩ := localSigma_pos_bounds (T := T) hx_exp t
  set σ₁ : ℝ := selbergLocalSigma T x t
  set u₁ : ℝ := σ₁ - 1 / 2
  have h81 : 8 / Real.log x = 8 * (1 / Real.log x) := by ring
  have hζ_nz : riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I) ≠ 0 := fun h0 ↦ havoid _ h0 (by simp)
  set Z := RiemannZeta.zetaZerosInBox 0 (8 * T)
  set Q_sum : ℝ := ∑' k : ℕ, (1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖
  have hZ_sep := zero_sep_of_avoid (T := T) hx_exp havoid
  have hp_pt := hperron ((σ₁ : ℂ) + (t : ℂ) * I)
    (by rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; linarith)
    (by rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; linarith)
    (by simp; linarith) (by simp; linarith) hζ_nz
  have hh_pt := hhad σ₁ ⟨hσ₁_gt, by linarith⟩ hζ_nz
  have hD_pt : |(∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
      ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
        (n : ℂ) ^ ((σ₁ : ℂ) + (t : ℂ) * I)).re| ≤ x ^ (6 * u₁) * Q_sum :=
    (Complex.abs_re_le_norm _).trans (norm_sum_selbergCubicWeight_div_cpow_le hx2 hσ₁_gt.le t)
  have hhad_lb : ∀ ρ ∈ Z,
      (3 / 32 : ℝ) * selbergZeroWeight u₁ |ρ.re - 1 / 2| (t - ρ.im) ≤
        (1 / 2 : ℝ) * hadamardPairedKernel u₁ |ρ.re - 1 / 2| (t - ρ.im) := fun ρ hρ ↦ by
    have := hadamardPairedKernel_ge_weight hu₁_pos (abs_nonneg _) le_rfl
      (by linarith : u₁ ≤ (4 / 3 : ℝ) * u₁) (hZ_sep ρ hρ).2
    linarith
  have hper_ub : ∀ ρ ∈ Z,
      ‖((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
          (cubicPerronZeroNumer x (ρ - ((σ₁ : ℂ) + (t : ℂ) * I)) /
            (ρ - ((σ₁ : ℂ) + (t : ℂ) * I)) ^ 3)‖ ≤
        (1 / 32 : ℝ) * selbergZeroWeight u₁ |ρ.re - 1 / 2| (t - ρ.im) := by
    intro ρ hρ
    by_cases hd_good : |ρ.re - 1 / 2| ≤ u₁ / 2
    · rw [selbergZeroWeight_of_le hd_good]
      set z : ℂ := ρ - ((σ₁ : ℂ) + (t : ℂ) * I)
      have hz_re : z.re = ρ.re - σ₁ := by simp [z]
      have hz_im : z.im = ρ.im - t := by simp [z]
      have hu1_half : u₁ / 2 ≤ σ₁ - ρ.re := by
        have := (le_abs_self (ρ.re - 1 / 2)).trans hd_good
        dsimp [u₁] at this ⊢; linarith
      have hexp_neg : z.re ≤ -4 * (1 / Real.log x) := by
        rw [hz_re]; linarith [hu1_half, hu₁_lb, h81]
      have hnum_le : ‖cubicPerronZeroNumer x z‖ ≤ 6 / 34 := by
        have h1 := norm_cubicPerronZeroNumer_le_of_re_nonpos (z := z) (by linarith : 1 ≤ x)
          (by linarith [hexp_neg, div_pos one_pos hlog_pos])
        have hle4 : Real.log x * z.re ≤ -4 := by
          have := mul_le_mul_of_nonneg_left hexp_neg hlog_pos.le
          have hm : Real.log x * (-4 * (1 / Real.log x)) = -4 := by field_simp [hlog_pos.ne']
          rwa [hm] at this
        have hpow_le : x ^ z.re ≤ 1 / 34 := by
          rw [Real.rpow_def_of_pos hx_pos]
          calc Real.exp (Real.log x * z.re)
              ≤ Real.exp (-4) := Real.exp_le_exp.mpr hle4
            _ = 1 / Real.exp 4 := by rw [Real.exp_neg, one_div]
            _ ≤ 1 / 34 := one_div_le_one_div_of_le (by norm_num) hexp4
        linarith
      have hden_sq : (1 / 4 : ℝ) * (u₁ ^ 2 + (t - ρ.im) ^ 2) ≤ ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]
        nlinarith [sq_nonneg (t - ρ.im), hu1_half, hu₁_pos]
      have hden_1 : 4 / Real.log x ≤ ‖z‖ := by
        have hre_le := Complex.abs_re_le_norm z
        rw [hz_re, abs_sub_comm, abs_of_pos (by linarith)] at hre_le
        have h4_u1 : 4 / Real.log x ≤ u₁ / 2 := by
          rw [show (4 : ℝ) / Real.log x = (8 / Real.log x) / 2 by ring]
          linarith [hu₁_lb]
        linarith [h4_u1, hu1_half, hre_le]
      have hden_cube : (1 / Real.log x) * (u₁ ^ 2 + (t - ρ.im) ^ 2) ≤ ‖z‖ ^ 3 := by
        calc (1 / Real.log x) * (u₁ ^ 2 + (t - ρ.im) ^ 2)
            = (4 / Real.log x) * ((1 / 4 : ℝ) * (u₁ ^ 2 + (t - ρ.im) ^ 2)) := by ring
          _ ≤ ‖z‖ * ‖z‖ ^ 2 := mul_le_mul hden_1 hden_sq (by positivity) (norm_nonneg _)
          _ = ‖z‖ ^ 3 := by ring
      have hinv_u1 : 1 / Real.log x ≤ u₁ / 8 := by linarith
      have hden_nz : u₁ ^ 2 + (t - ρ.im) ^ 2 ≠ 0 := by positivity
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_div, norm_pow]
      calc (4 / (5 * (Real.log x) ^ 2)) * (‖cubicPerronZeroNumer x z‖ / ‖z‖ ^ 3)
          ≤ (4 / (5 * (Real.log x) ^ 2)) *
              ((6 / 34 : ℝ) / ((1 / Real.log x) * (u₁ ^ 2 + (t - ρ.im) ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ (by norm_num) hnum_le (by positivity) hden_cube) (by positivity)
        _ = (12 / 85 : ℝ) * (1 / Real.log x) / (u₁ ^ 2 + (t - ρ.im) ^ 2) := by
            field_simp [hlog_pos.ne', hden_nz]; ring
        _ ≤ (12 / 85 : ℝ) * (u₁ / 8) / (u₁ ^ 2 + (t - ρ.im) ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_u1 (by norm_num)) (by positivity)
        _ = (3 / 170 : ℝ) * (u₁ / (u₁ ^ 2 + (t - ρ.im) ^ 2)) := by ring
        _ ≤ (1 / 32 : ℝ) * (u₁ / (u₁ ^ 2 + (t - ρ.im) ^ 2)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · push Not at hd_good
      rw [selbergZeroWeight_of_gt hd_good]
      have hinact := norm_cubic_zero_kernel_inactive_le hx_exp hσ₁_gt.le hρ hd_good
      have hrpow_le1 : x ^ (-(σ₁ - 1 / 2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hinv_u1 : 1 / Real.log x ≤ u₁ / 8 := by linarith
      calc ‖((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
              (cubicPerronZeroNumer x (ρ - ((σ₁ : ℂ) + (t : ℂ) * I)) /
                (ρ - ((σ₁ : ℂ) + (t : ℂ) * I)) ^ 3)‖
          ≤ (1 / 200 : ℝ) * (1 / Real.log x) * x ^ (-(σ₁ - 1 / 2)) / (t - ρ.im) ^ 2 := hinact
        _ ≤ (1 / 200 : ℝ) * (u₁ / 8) * 1 / (t - ρ.im) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hinv_u1 (by norm_num))
                hrpow_le1 (by positivity) (by positivity))
              (sq_nonneg _)
        _ = (1 / 1600 : ℝ) * (u₁ / (t - ρ.im) ^ 2) := by ring
        _ ≤ (1 / 32 : ℝ) * (u₁ / (t - ρ.im) ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  set H_sum := (1 / 2 : ℝ) * ∑ ρ ∈ Z,
    (RiemannZeta.zetaZeroOrder ρ : ℝ) * hadamardPairedKernel u₁ |ρ.re - 1 / 2| (t - ρ.im)
  set P_sum := (((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) * ∑ ρ ∈ Z,
    (RiemannZeta.zetaZeroOrder ρ : ℂ) *
      cubicPerronZeroNumer x (ρ - ((σ₁ : ℂ) + (t : ℂ) * I)) /
      (ρ - ((σ₁ : ℂ) + (t : ℂ) * I)) ^ 3).re
  have hHP_ub : H_sum + P_sum ≤ C_p / Real.log x + C_h * Real.log T + x ^ (6 * u₁) * Q_sum := by
    have hp_re := (Complex.abs_re_le_norm _).trans hp_pt
    simp only [Complex.sub_re, Complex.neg_re] at hp_re
    have h1 := (abs_le.mp hp_re).1
    have h2 := (abs_le.mp hh_pt).2
    have h3 := (abs_le.mp hD_pt).1
    dsimp only [H_sum, P_sum, Z, u₁] at h1 h2 h3 ⊢
    linarith
  have hH_lb_sum : (3 / 32 : ℝ) * ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
        selbergZeroWeight u₁ |ρ.re - 1 / 2| (t - ρ.im) ≤ H_sum := by
    dsimp [H_sum]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    have := mul_le_mul_of_nonneg_left (hhad_lb ρ hρ)
      (Nat.cast_nonneg (RiemannZeta.zetaZeroOrder ρ))
    linarith
  have hP_abs_sum : |P_sum| ≤
      (1 / 32 : ℝ) * ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
        selbergZeroWeight u₁ |ρ.re - 1 / 2| (t - ρ.im) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    have hrew : ((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
          ((RiemannZeta.zetaZeroOrder ρ : ℂ) *
            cubicPerronZeroNumer x (ρ - ((σ₁ : ℂ) + (t : ℂ) * I)) /
            (ρ - ((σ₁ : ℂ) + (t : ℂ) * I)) ^ 3) =
        (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          (((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
            (cubicPerronZeroNumer x (ρ - ((σ₁ : ℂ) + (t : ℂ) * I)) /
              (ρ - ((σ₁ : ℂ) + (t : ℂ) * I)) ^ 3)) := by ring
    rw [hrew, norm_mul, Complex.norm_natCast]
    have hm := mul_le_mul_of_nonneg_left (hper_ub ρ hρ)
      (Nat.cast_nonneg (RiemannZeta.zetaZeroOrder ρ))
    linarith
  have hP_lb := (abs_le.mp hP_abs_sum).1
  linarith [hH_lb_sum, hHP_ub, hP_lb]

private lemma abs_integral_cubic_strip_left_le {C_h T x t : ℝ} (hC_h : 0 < C_h) (hT : 100 ≤ T)
    (hx_exp : Real.exp 16 ≤ x) (ht_lo : T ≤ t)
    (havoid : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t)
    (hhad : ∀ σ : ℝ, σ ∈ Set.Ioc (1 / 2) 2 → riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 →
      |-(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re +
          (1 / 2 : ℝ) * ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im)| ≤
        C_h * Real.log T) :
    |∫ σ in (1 / 2 : ℝ)..(1 / 2 + (4 / 3 : ℝ) * (selbergLocalSigma T x t - 1 / 2)),
        (σ - 1 / 2) *
          ((-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re -
            (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
              ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
                (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re)| ≤
      C_h * (selbergLocalSigma T x t - 1 / 2) ^ 2 * Real.log T +
        (selbergLocalSigma T x t - 1 / 2) ^ 2 *
          x ^ (8 * (selbergLocalSigma T x t - 1 / 2)) *
          (∑' k : ℕ, (1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖) +
        6 * (selbergLocalSigma T x t - 1 / 2) ^ 2 *
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              selbergZeroWeight (selbergLocalSigma T x t - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im) := by
  obtain ⟨_, _, hx2, hx_pos, _⟩ := exp_sixteen_bounds hx_exp
  obtain ⟨hu₁_pos, _, _, _, hσ₂_lt2⟩ := localSigma_pos_bounds (T := T) hx_exp t
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have hexp1 : Real.exp 1 ≤ 100 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (hexp1.trans hT))
  set u₁ : ℝ := selbergLocalSigma T x t - 1 / 2
  set σ₂ : ℝ := 1 / 2 + (4 / 3 : ℝ) * u₁
  have hσ₂_gt : 1 / 2 < σ₂ := by dsimp [σ₂]; linarith
  have hζ_nz : ∀ σ : ℝ, riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := fun σ h0 ↦
    havoid _ h0 (by simp)
  set Z := RiemannZeta.zetaZerosInBox 0 (8 * T)
  set Q_sum : ℝ := ∑' k : ℕ, (1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖
  have hQ_nn : 0 ≤ Q_sum := tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (norm_nonneg _)
  have hZ_sep := zero_sep_of_avoid (T := T) hx_exp havoid
  have hc_ld := continuous_re_neg_logDeriv_zeta_horiz (by linarith : 1 ≤ t) hζ_nz
  have hc_D := continuous_re_cubicDirichletPoly_horiz x t
  let D_poly : ℝ → ℂ := fun σ ↦
    ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
      ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
        (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)
  let h_err : ℝ → ℝ := fun σ ↦
    (-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re +
      (1 / 2 : ℝ) * ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
        hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im)
  have hc_k : ∀ ρ ∈ Z, Continuous (fun σ : ℝ ↦
      hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im)) := fun ρ hρ ↦
    continuous_hadamardPairedKernel_sub_left (1 / 2) |ρ.re - 1 / 2| (t - ρ.im) (hZ_sep ρ hρ).1
  have hc_herr : Continuous (fun σ : ℝ ↦ (σ - 1 / 2) * h_err σ) :=
    (by fun_prop : Continuous fun σ : ℝ ↦ σ - 1 / 2).mul
      (hc_ld.add (continuous_const.mul (continuous_finsetSum _ fun ρ hρ ↦
        continuous_const.mul (hc_k ρ hρ))))
  have hc_wD : Continuous (fun σ : ℝ ↦ (σ - 1 / 2) * (D_poly σ).re) :=
    (by fun_prop : Continuous fun σ : ℝ ↦ σ - 1 / 2).mul hc_D
  have hc_wk : Continuous (fun σ : ℝ ↦ (σ - 1 / 2) * ((1 / 2 : ℝ) * ∑ ρ ∈ Z,
      (RiemannZeta.zetaZeroOrder ρ : ℝ) *
        hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im))) :=
    (by fun_prop : Continuous fun σ : ℝ ↦ σ - 1 / 2).mul
      (continuous_const.mul (continuous_finsetSum _ fun ρ hρ ↦
        continuous_const.mul (hc_k ρ hρ)))
  let f12 : ℝ → ℝ := fun σ ↦ (σ - 1 / 2) * h_err σ - (σ - 1 / 2) * (D_poly σ).re
  let f3 : ℝ → ℝ := fun σ ↦ (σ - 1 / 2) * ((1 / 2 : ℝ) * ∑ ρ ∈ Z,
    (RiemannZeta.zetaZeroOrder ρ : ℝ) *
      hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im))
  have hc_f12 : Continuous f12 := hc_herr.sub hc_wD
  have hsplit_fn : ∀ σ : ℝ,
      (σ - 1 / 2) * ((-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re - (D_poly σ).re) =
        f12 σ - f3 σ := fun σ ↦ by
    dsimp [f12, f3, h_err]; ring
  change |∫ σ in (1 / 2 : ℝ)..σ₂,
    (σ - 1 / 2) * ((-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re - (D_poly σ).re)| ≤ _
  rw [intervalIntegral.integral_congr fun σ _ ↦ hsplit_fn σ,
    intervalIntegral.integral_sub (hc_f12.intervalIntegrable (μ := volume) _ _)
      (hc_wk.intervalIntegrable (μ := volume) _ _)]
  have hf12_int : (∫ σ in (1 / 2 : ℝ)..σ₂, f12 σ) =
      (∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * h_err σ) -
        ∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * (D_poly σ).re :=
    intervalIntegral.integral_sub (hc_herr.intervalIntegrable (μ := volume) _ _)
      (hc_wD.intervalIntegrable (μ := volume) _ _)
  rw [hf12_int]
  have herr_int : |∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * h_err σ| ≤
      C_h * u₁ ^ 2 * Real.log T := by
    have hae : ∀ᵐ σ : ℝ ∂volume.restrict (Set.Ioc (1 / 2) σ₂),
        |(σ - 1 / 2) * h_err σ| ≤ (σ - 1 / 2) * (C_h * Real.log T) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ ⟨hgt, hle⟩
      rw [abs_mul, abs_of_pos (by linarith)]
      have hh := hhad σ ⟨hgt, hle.trans hσ₂_lt2.le⟩ (hζ_nz σ)
      have heq_h : h_err σ = -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re +
          (1 / 2 : ℝ) * ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im) := by
        dsimp [h_err, Z]
      rw [heq_h]
      exact mul_le_mul_of_nonneg_left hh (by linarith)
    have h1 : |∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * h_err σ| ≤
        ∫ σ in (1 / 2 : ℝ)..σ₂, |(σ - 1 / 2) * h_err σ| :=
      intervalIntegral.abs_integral_le_integral_abs (μ := volume) hσ₂_gt.le
    have h2 : (∫ σ in (1 / 2 : ℝ)..σ₂, |(σ - 1 / 2) * h_err σ|) ≤
        ∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * (C_h * Real.log T) := by
      rw [intervalIntegral.integral_of_le hσ₂_gt.le, intervalIntegral.integral_of_le hσ₂_gt.le]
      exact MeasureTheory.integral_mono_ae
        ((hc_herr.abs.intervalIntegrable (μ := volume) (1 / 2) σ₂).1)
        (((by fun_prop : Continuous fun σ : ℝ ↦ (σ - 1 / 2) * (C_h * Real.log T)).intervalIntegrable
          (μ := volume) (1 / 2) σ₂).1) hae
    have hlin_eval : ∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * (C_h * Real.log T) =
        (8 / 9 : ℝ) * C_h * u₁ ^ 2 * Real.log T := by
      have hd : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) σ₂,
          HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2 / 2 * (C_h * Real.log T))
            ((σ - 1 / 2) * (C_h * Real.log T)) σ := fun σ _ ↦ by
        refine (((((hasDerivAt_id' σ).sub_const (1 / 2)).pow 2).div_const 2).mul_const
          (C_h * Real.log T)).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)]
      dsimp [σ₂]; ring
    rw [hlin_eval] at h2
    nlinarith [h1.trans h2, mul_pos hC_h (mul_pos (sq_pos_of_pos hu₁_pos)
      (lt_of_lt_of_le zero_lt_one hlogT_ge1))]
  have hD_int : |∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * (D_poly σ).re| ≤
      u₁ ^ 2 * x ^ (8 * u₁) * Q_sum := by
    calc |∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * (D_poly σ).re|
        ≤ ∫ σ in (1 / 2 : ℝ)..σ₂, |(σ - 1 / 2) * (D_poly σ).re| :=
          intervalIntegral.abs_integral_le_integral_abs hσ₂_gt.le
      _ ≤ ∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * (x ^ (8 * u₁) * Q_sum) := by
          refine intervalIntegral.integral_mono_on (μ := volume) hσ₂_gt.le
            (hc_wD.abs.intervalIntegrable (μ := volume) _ _)
            ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)
            fun σ ⟨hlo, hhi⟩ ↦ ?_
          rw [abs_mul, abs_of_nonneg (by linarith)]
          refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by linarith)
          refine (norm_sum_selbergCubicWeight_div_cpow_le hx2 hlo t).trans ?_
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [σ₂] at hhi; linarith))
            hQ_nn
      _ = (8 / 9 : ℝ) * u₁ ^ 2 * x ^ (8 * u₁) * Q_sum := by
          have hd : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) σ₂,
              HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2 / 2 * (x ^ (8 * u₁) * Q_sum))
                ((σ - 1 / 2) * (x ^ (8 * u₁) * Q_sum)) σ := fun σ _ ↦ by
            refine (((((hasDerivAt_id' σ).sub_const (1 / 2)).pow 2).div_const 2).mul_const
              _).congr_deriv ?_
            ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)]
          dsimp [σ₂]; ring
      _ ≤ u₁ ^ 2 * x ^ (8 * u₁) * Q_sum := by
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg u₁)
            (Real.rpow_nonneg hx_pos.le (8 * u₁))) hQ_nn]
  have hwk_int : |∫ σ in (1 / 2 : ℝ)..σ₂,
      (σ - 1 / 2) * ((1 / 2 : ℝ) * ∑ ρ ∈ Z,
        (RiemannZeta.zetaZeroOrder ρ : ℝ) *
          hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im))| ≤
      6 * u₁ ^ 2 * ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
        selbergZeroWeight u₁ |ρ.re - 1 / 2| (t - ρ.im) := by
    have hrw : (fun σ : ℝ ↦
        (σ - 1 / 2) * ((1 / 2 : ℝ) * ∑ ρ ∈ Z,
          (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im))) =
        fun σ : ℝ ↦ ∑ ρ ∈ Z, ((1 / 2 : ℝ) * (RiemannZeta.zetaZeroOrder ρ : ℝ)) *
          ((σ - 1 / 2) * hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im)) := by
      ext σ; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hc_term : ∀ ρ ∈ Z, Continuous (fun σ : ℝ ↦
        ((1 / 2 : ℝ) * (RiemannZeta.zetaZeroOrder ρ : ℝ)) *
          ((σ - 1 / 2) * hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im))) :=
      fun ρ hρ ↦ continuous_const.mul ((by fun_prop : Continuous fun σ : ℝ ↦ σ - 1 / 2).mul
        (hc_k ρ hρ))
    rw [intervalIntegral.integral_congr fun σ _ ↦ congrFun hrw σ,
      intervalIntegral.integral_finsetSum fun ρ hρ ↦
        (hc_term ρ hρ).intervalIntegrable (μ := volume) _ _]
    calc |∑ ρ ∈ Z, _|
        ≤ ∑ ρ ∈ Z, |∫ σ in (1 / 2 : ℝ)..σ₂,
            ((1 / 2 : ℝ) * (RiemannZeta.zetaZeroOrder ρ : ℝ)) *
              ((σ - 1 / 2) * hadamardPairedKernel (σ - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ρ ∈ Z, 6 * u₁ ^ 2 * ((RiemannZeta.zetaZeroOrder ρ : ℝ) *
            selbergZeroWeight u₁ |ρ.re - 1 / 2| (t - ρ.im)) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          rw [intervalIntegral.integral_const_mul, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (RiemannZeta.zetaZeroOrder ρ : ℝ))]
          have hshift := intervalIntegral.integral_comp_sub_right
            (fun u : ℝ ↦ u * hadamardPairedKernel u |ρ.re - 1 / 2| (t - ρ.im)) (1 / 2 : ℝ)
            (a := 1 / 2) (b := σ₂)
          rw [sub_self, show σ₂ - 1 / 2 = (4 / 3 : ℝ) * u₁ by dsimp [σ₂]; ring] at hshift
          rw [hshift]
          have hbd := abs_integral_mul_hadamardPairedKernel_le hu₁_pos (abs_nonneg _)
            (hZ_sep ρ hρ).1 (hZ_sep ρ hρ).2
          nlinarith [Nat.cast_nonneg (α := ℝ) (RiemannZeta.zetaZeroOrder ρ)]
      _ = 6 * u₁ ^ 2 * ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            selbergZeroWeight u₁ |ρ.re - 1 / 2| (t - ρ.im) := (Finset.mul_sum _ _ _).symm
  calc |((∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * h_err σ) -
          ∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * (D_poly σ).re) -
        ∫ σ in (1 / 2 : ℝ)..σ₂, f3 σ|
      ≤ |(∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * h_err σ) -
          ∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * (D_poly σ).re| +
        |∫ σ in (1 / 2 : ℝ)..σ₂, f3 σ| := abs_sub _ _
    _ ≤ |∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * h_err σ| +
          |∫ σ in (1 / 2 : ℝ)..σ₂, (σ - 1 / 2) * (D_poly σ).re| +
          |∫ σ in (1 / 2 : ℝ)..σ₂, f3 σ| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add herr_int hD_int) hwk_int

private lemma continuous_cubicPerronZeroNumer_horiz {x : ℝ} (hx_pos : 0 < x) (ρ : ℂ) (t : ℝ) :
    Continuous (fun σ : ℝ ↦ cubicPerronZeroNumer x (ρ - ((σ : ℂ) + (t : ℂ) * I))) := by
  have hc : ∀ k : ℂ, Continuous (fun σ : ℝ ↦
      (x : ℂ) ^ (k * (ρ - ((σ : ℂ) + (t : ℂ) * I)))) := fun k ↦
    Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
  unfold cubicPerronZeroNumer
  have hc1 : Continuous (fun σ : ℝ ↦ (x : ℂ) ^ (ρ - ((σ : ℂ) + (t : ℂ) * I))) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
  exact (((hc 3).sub (hc 2)).sub (continuous_const.mul (hc (3 / 2)))).add
    (continuous_const.mul hc1)

private lemma integral_inv_log_mul_exp_neg_half_le {L a b : ℝ} (hL : 0 < L) (_hab : a ≤ b)
    (c : ℝ) (hc_le : c ≤ a) :
    (∫ σ in a..b, (1 / L) * Real.exp (-(L / 2) * (σ - c))) ≤ 2 / L ^ 2 := by
  let F_e : ℝ → ℝ := fun σ ↦ -(2 / L ^ 2) * Real.exp (-(L / 2) * (σ - c))
  have hd_e : ∀ σ ∈ Set.uIcc a b,
      HasDerivAt F_e ((1 / L) * Real.exp (-(L / 2) * (σ - c))) σ := fun σ _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(L / 2) * (s - c)) (-(L / 2)) σ := by
      simpa using (((hasDerivAt_id' σ).sub_const c).const_mul (-(L / 2)))
    refine (h1.exp.const_mul (-(2 / L ^ 2))).congr_deriv ?_
    field_simp [hL.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_e
    ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) a b)]
  dsimp [F_e]
  have hexp_le1 : Real.exp (-(L / 2) * (a - c)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hL, hc_le])
  have hpos_b : 0 < (2 / L ^ 2) * Real.exp (-(L / 2) * (b - c)) := by positivity
  have hbd_a : (2 / L ^ 2) * Real.exp (-(L / 2) * (a - c)) ≤ 2 / L ^ 2 :=
    mul_le_of_le_one_right (by positivity) hexp_le1
  linarith

private lemma abs_integral_cubic_zero_term_le {T x t : ℝ} (hx_exp : Real.exp 16 ≤ x) {ρ : ℂ}
    (hρ : ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T)) (hΔ : t - ρ.im ≠ 0) :
    |∫ σ in (1 / 2 + (4 / 3 : ℝ) * (selbergLocalSigma T x t - 1 / 2))..2,
        (σ - 1 / 2) *
          (((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
            (cubicPerronZeroNumer x (ρ - ((σ : ℂ) + (t : ℂ) * I)) /
              (ρ - ((σ : ℂ) + (t : ℂ) * I)) ^ 3)).re| ≤
      (selbergLocalSigma T x t - 1 / 2) ^ 2 *
        selbergZeroWeight (selbergLocalSigma T x t - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im) := by
  obtain ⟨_, hlog_pos, _, hx_pos, _⟩ := exp_sixteen_bounds hx_exp
  obtain ⟨hu₁_pos, hu₁_lb, hσ₁_gt, _, hσ₂_lt2⟩ := localSigma_pos_bounds (T := T) hx_exp t
  set u₁ : ℝ := selbergLocalSigma T x t - 1 / 2
  set σ₂ : ℝ := 1 / 2 + (4 / 3 : ℝ) * u₁
  have hσ₁_le_σ₂ : selbergLocalSigma T x t ≤ σ₂ := by dsimp [σ₂, u₁]; linarith
  have h81 : 8 / Real.log x = 8 * (1 / Real.log x) := by ring
  let p_zero : ℝ → ℝ := fun σ ↦
    (((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
      (cubicPerronZeroNumer x (ρ - ((σ : ℂ) + (t : ℂ) * I)) /
        (ρ - ((σ : ℂ) + (t : ℂ) * I)) ^ 3)).re
  have hne : ∀ σ : ℝ, ρ - ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := fun σ h0 ↦ by
    have := congrArg Complex.im h0; simp at this
    exact hΔ (by linarith)
  have hc_pz : Continuous p_zero :=
    Complex.continuous_re.comp (continuous_const.mul
      ((continuous_cubicPerronZeroNumer_horiz hx_pos ρ t).div (by fun_prop)
        fun σ ↦ pow_ne_zero 3 (hne σ)))
  change |∫ σ in σ₂..2, (σ - 1 / 2) * p_zero σ| ≤ _
  by_cases hd_good : |ρ.re - 1 / 2| ≤ u₁ / 2
  · rw [selbergZeroWeight_of_le hd_good]
    have hpt_good : ∀ σ ∈ Set.Icc σ₂ 2,
        |(σ - 1 / 2) * p_zero σ| ≤
          (6 * u₁ / (u₁ ^ 2 + (t - ρ.im) ^ 2)) *
            ((1 / Real.log x) * Real.exp (-(Real.log x / 2) * (σ - σ₂))) := by
      intro σ ⟨hlo, _⟩
      have hσ_gt : 1 / 2 < σ := lt_of_lt_of_le hσ₁_gt (hσ₁_le_σ₂.trans hlo)
      rw [abs_mul, abs_of_pos (by linarith)]
      dsimp [p_zero]
      set z : ℂ := ρ - ((σ : ℂ) + (t : ℂ) * I)
      have hz_re : z.re = ρ.re - σ := by simp [z]
      have hz_im : z.im = ρ.im - t := by simp [z]
      have hnorm_le := Complex.abs_re_le_norm
        (((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) * (cubicPerronZeroNumer x z / z ^ 3))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_div,
        norm_pow] at hnorm_le
      have h56 : (5 / 6 : ℝ) * u₁ ≤ σ - ρ.re := by
        have := (le_abs_self (ρ.re - 1 / 2)).trans hd_good
        dsimp [σ₂] at hlo; linarith
      have hden_sq : (1 / 2 : ℝ) * (u₁ ^ 2 + (t - ρ.im) ^ 2) ≤ ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]
        nlinarith [sq_nonneg (t - ρ.im), h56, hu₁_pos]
      have hden_1 : 4 / Real.log x ≤ ‖z‖ := by
        have hre_le := Complex.abs_re_le_norm z
        rw [hz_re, abs_sub_comm, abs_of_pos (by linarith)] at hre_le
        have h4_u1 : 4 / Real.log x ≤ u₁ / 2 := by
          rw [show (4 : ℝ) / Real.log x = (8 / Real.log x) / 2 by ring]
          linarith [hu₁_lb]
        linarith [h4_u1, h56, hu₁_pos, hre_le]
      have hden_cube : (2 / Real.log x) * (u₁ ^ 2 + (t - ρ.im) ^ 2) ≤ ‖z‖ ^ 3 := by
        calc (2 / Real.log x) * (u₁ ^ 2 + (t - ρ.im) ^ 2)
            = (4 / Real.log x) * ((1 / 2 : ℝ) * (u₁ ^ 2 + (t - ρ.im) ^ 2)) := by ring
          _ ≤ ‖z‖ * ‖z‖ ^ 2 := mul_le_mul hden_1 hden_sq (by positivity) (norm_nonneg _)
          _ = ‖z‖ ^ 3 := by ring
      have hz_re_le : z.re ≤ -(σ - σ₂) := by
        rw [hz_re]
        have := (le_abs_self (ρ.re - 1 / 2)).trans hd_good
        dsimp [σ₂]; linarith
      have hnum_le : ‖cubicPerronZeroNumer x z‖ ≤ 6 * Real.exp (-Real.log x * (σ - σ₂)) := by
        refine (norm_cubicPerronZeroNumer_le_of_re_nonpos (by linarith : 1 ≤ x)
          (by linarith)).trans ?_
        rw [Real.rpow_def_of_pos hx_pos]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hz_re_le, hlog_pos])) (by norm_num)
      have hlin_exp : (σ - 1 / 2) * Real.exp (-Real.log x * (σ - σ₂)) ≤
          2 * u₁ * Real.exp (-(Real.log x / 2) * (σ - σ₂)) := by
        set v : ℝ := σ - σ₂
        have hv : 0 ≤ v := by dsimp [v]; linarith
        have hv_bd : v * Real.exp (-(Real.log x / 2) * v) ≤ 2 * (1 / Real.log x) := by
          have h2d : 2 * (1 / Real.log x) = 2 / Real.log x := by ring
          rw [h2d, show -(Real.log x / 2) * v = -((Real.log x / 2) * v) by ring,
            Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hlog_pos]
          linarith [Real.add_one_le_exp ((Real.log x / 2) * v)]
        have hexp_split : Real.exp (-Real.log x * v) =
            Real.exp (-(Real.log x / 2) * v) * Real.exp (-(Real.log x / 2) * v) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp_le1 : Real.exp (-(Real.log x / 2) * v) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hv, hlog_pos])
        rw [show σ - 1 / 2 = (4 / 3 : ℝ) * u₁ + v by dsimp [v, σ₂]; ring, hexp_split]
        calc ((4 / 3 : ℝ) * u₁ + v) *
              (Real.exp (-(Real.log x / 2) * v) * Real.exp (-(Real.log x / 2) * v))
            = ((4 / 3 : ℝ) * u₁ * Real.exp (-(Real.log x / 2) * v) +
                v * Real.exp (-(Real.log x / 2) * v)) *
              Real.exp (-(Real.log x / 2) * v) := by ring
          _ ≤ ((4 / 3 : ℝ) * u₁ * 1 + 2 * (1 / Real.log x)) *
                Real.exp (-(Real.log x / 2) * v) :=
              mul_le_mul_of_nonneg_right
                (add_le_add (mul_le_mul_of_nonneg_left hexp_le1 (by positivity)) hv_bd)
                (by positivity)
          _ ≤ (2 * u₁) * Real.exp (-(Real.log x / 2) * v) :=
              mul_le_mul_of_nonneg_right (by linarith [hu₁_lb, h81]) (by positivity)
      have hden_nz : u₁ ^ 2 + (t - ρ.im) ^ 2 ≠ 0 := by positivity
      calc (σ - 1 / 2) * |p_zero σ|
          ≤ (σ - 1 / 2) * ((4 / (5 * (Real.log x) ^ 2)) *
              (6 * Real.exp (-Real.log x * (σ - σ₂)) /
                ((2 / Real.log x) * (u₁ ^ 2 + (t - ρ.im) ^ 2)))) :=
            mul_le_mul_of_nonneg_left
              (hnorm_le.trans (mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) hnum_le (by positivity) hden_cube) (by positivity)))
              (by linarith)
        _ = (12 / 5 : ℝ) * (1 / (u₁ ^ 2 + (t - ρ.im) ^ 2)) * (1 / Real.log x) *
              ((σ - 1 / 2) * Real.exp (-Real.log x * (σ - σ₂))) := by
            field_simp [hden_nz, hlog_pos.ne']; ring
        _ ≤ 3 * (1 / (u₁ ^ 2 + (t - ρ.im) ^ 2)) * (1 / Real.log x) *
              (2 * u₁ * Real.exp (-(Real.log x / 2) * (σ - σ₂))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
              hlin_exp (by positivity) (by positivity)
        _ = (6 * u₁ / (u₁ ^ 2 + (t - ρ.im) ^ 2)) *
              ((1 / Real.log x) * Real.exp (-(Real.log x / 2) * (σ - σ₂))) := by ring
    have hexp_int := integral_inv_log_mul_exp_neg_half_le hlog_pos hσ₂_lt2.le σ₂ le_rfl
    have h2_sq : 12 / (Real.log x) ^ 2 ≤ u₁ ^ 2 := by
      have h4_le : 4 / Real.log x ≤ u₁ := by
        have : 4 / Real.log x = 4 * (1 / Real.log x) := by ring
        linarith [hu₁_lb, h81]
      have hsq := pow_le_pow_left₀ (by positivity) h4_le 2
      rw [div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num] at hsq
      exact (div_le_div_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 16) (by positivity)).trans hsq
    calc |∫ σ in σ₂..2, (σ - 1 / 2) * p_zero σ|
        ≤ ∫ σ in σ₂..2, |(σ - 1 / 2) * p_zero σ| :=
          intervalIntegral.abs_integral_le_integral_abs hσ₂_lt2.le
      _ ≤ ∫ σ in σ₂..2, (6 * u₁ / (u₁ ^ 2 + (t - ρ.im) ^ 2)) *
            ((1 / Real.log x) * Real.exp (-(Real.log x / 2) * (σ - σ₂))) :=
          intervalIntegral.integral_mono_on (μ := volume) hσ₂_lt2.le
            (Continuous.intervalIntegrable
              (((by fun_prop : Continuous fun σ : ℝ ↦ σ - 1 / 2).mul hc_pz).abs)
              (μ := volume) σ₂ 2)
            ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) σ₂ 2) hpt_good
      _ = (6 * u₁ / (u₁ ^ 2 + (t - ρ.im) ^ 2)) *
            ∫ σ in σ₂..2, (1 / Real.log x) * Real.exp (-(Real.log x / 2) * (σ - σ₂)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (6 * u₁ / (u₁ ^ 2 + (t - ρ.im) ^ 2)) * (2 / (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_int (by positivity)
      _ = (12 / (Real.log x) ^ 2) * (u₁ / (u₁ ^ 2 + (t - ρ.im) ^ 2)) := by ring
      _ ≤ u₁ ^ 2 * (u₁ / (u₁ ^ 2 + (t - ρ.im) ^ 2)) :=
          mul_le_mul_of_nonneg_right h2_sq (by positivity)
  · push Not at hd_good
    rw [selbergZeroWeight_of_gt hd_good]
    have hpt_bad : ∀ σ ∈ Set.Icc σ₂ 2,
        |(σ - 1 / 2) * p_zero σ| ≤
          ((1 / 100 : ℝ) / ((Real.log x) * (t - ρ.im) ^ 2)) *
            ((1 / Real.log x) * Real.exp (-(Real.log x / 2) * (σ - 1 / 2))) := by
      intro σ ⟨hlo, _⟩
      have hσ_gt : 1 / 2 < σ := lt_of_lt_of_le hσ₁_gt (hσ₁_le_σ₂.trans hlo)
      rw [abs_mul, abs_of_pos (by linarith)]
      have hinact := (Complex.abs_re_le_norm _).trans
        (norm_cubic_zero_kernel_inactive_le hx_exp hσ_gt.le hρ hd_good)
      set u : ℝ := σ - 1 / 2
      have hu_pos : 0 < u := by dsimp [u]; linarith
      have hu_exp : u * x ^ (-u) ≤ 2 * (1 / Real.log x) * Real.exp (-(Real.log x / 2) * u) := by
        rw [Real.rpow_def_of_pos hx_pos,
          show Real.log x * -u = -(Real.log x / 2) * u + -(Real.log x / 2) * u by ring,
          Real.exp_add]
        have hu_bd : u * Real.exp (-(Real.log x / 2) * u) ≤ 2 * (1 / Real.log x) := by
          have h2d : 2 * (1 / Real.log x) = 2 / Real.log x := by ring
          rw [h2d, show -(Real.log x / 2) * u = -((Real.log x / 2) * u) by ring,
            Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hlog_pos]
          linarith [Real.add_one_le_exp ((Real.log x / 2) * u)]
        calc u * (Real.exp (-(Real.log x / 2) * u) * Real.exp (-(Real.log x / 2) * u))
            = (u * Real.exp (-(Real.log x / 2) * u)) * Real.exp (-(Real.log x / 2) * u) := by ring
          _ ≤ (2 * (1 / Real.log x)) * Real.exp (-(Real.log x / 2) * u) :=
              mul_le_mul_of_nonneg_right hu_bd (by positivity)
      calc u * |p_zero σ|
          ≤ u * ((1 / 200 : ℝ) * (1 / Real.log x) * x ^ (-u) / (t - ρ.im) ^ 2) :=
            mul_le_mul_of_nonneg_left hinact hu_pos.le
        _ = ((1 / 200 : ℝ) * (1 / Real.log x) / (t - ρ.im) ^ 2) * (u * x ^ (-u)) := by ring
        _ ≤ ((1 / 200 : ℝ) * (1 / Real.log x) / (t - ρ.im) ^ 2) *
              (2 * (1 / Real.log x) * Real.exp (-(Real.log x / 2) * u)) :=
            mul_le_mul_of_nonneg_left hu_exp (by positivity)
        _ = ((1 / 100 : ℝ) / ((Real.log x) * (t - ρ.im) ^ 2)) *
              ((1 / Real.log x) * Real.exp (-(Real.log x / 2) * u)) := by
            have hΔ2_nz : (t - ρ.im) ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
            field_simp [hlog_pos.ne', hΔ2_nz]
            ring
    have hexp_int := integral_inv_log_mul_exp_neg_half_le hlog_pos hσ₂_lt2.le (1 / 2)
      (hσ₁_gt.le.trans hσ₁_le_σ₂)
    have hcube_lb : (1 / 50 : ℝ) / (Real.log x) ^ 3 ≤ u₁ ^ 3 := by
      have hcube := pow_le_pow_left₀ (by positivity) hu₁_lb 3
      rw [div_pow, show (8 : ℝ) ^ 3 = 512 by norm_num] at hcube
      exact (div_le_div_of_nonneg_right (by norm_num : (1 / 50 : ℝ) ≤ 512) (by positivity)).trans
        hcube
    calc |∫ σ in σ₂..2, (σ - 1 / 2) * p_zero σ|
        ≤ ∫ σ in σ₂..2, |(σ - 1 / 2) * p_zero σ| :=
          intervalIntegral.abs_integral_le_integral_abs hσ₂_lt2.le
      _ ≤ ∫ σ in σ₂..2, ((1 / 100 : ℝ) / ((Real.log x) * (t - ρ.im) ^ 2)) *
            ((1 / Real.log x) * Real.exp (-(Real.log x / 2) * (σ - 1 / 2))) :=
          intervalIntegral.integral_mono_on (μ := volume) hσ₂_lt2.le
            (Continuous.intervalIntegrable
              (((by fun_prop : Continuous fun σ : ℝ ↦ σ - 1 / 2).mul hc_pz).abs)
              (μ := volume) σ₂ 2)
            ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) σ₂ 2) hpt_bad
      _ = ((1 / 100 : ℝ) / ((Real.log x) * (t - ρ.im) ^ 2)) *
            ∫ σ in σ₂..2, (1 / Real.log x) * Real.exp (-(Real.log x / 2) * (σ - 1 / 2)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ ((1 / 100 : ℝ) / ((Real.log x) * (t - ρ.im) ^ 2)) * (2 / (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_int (by positivity)
      _ = ((1 / 50 : ℝ) / (Real.log x) ^ 3) / (t - ρ.im) ^ 2 := by
          field_simp [hlog_pos.ne']; ring
      _ ≤ u₁ ^ 3 / (t - ρ.im) ^ 2 :=
          div_le_div_of_nonneg_right hcube_lb (sq_nonneg _)
      _ = u₁ ^ 2 * (u₁ / (t - ρ.im) ^ 2) := by ring

private lemma abs_integral_cubic_strip_right_le {C_p T x t : ℝ} (hC_p : 0 < C_p) (hT : 100 ≤ T)
    (hx_exp : Real.exp 16 ≤ x) (ht_lo : T ≤ t) (ht_hi : t ≤ 2 * T)
    (havoid : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t)
    (hperron : ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 2 → T - 1 ≤ s.im → s.im ≤ 2 * T + 1 →
      riemannZeta s ≠ 0 →
      ‖(-logDeriv riemannZeta s) -
          (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
            ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
              (n : ℂ) ^ s) -
          ((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
            ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
              (RiemannZeta.zetaZeroOrder ρ : ℂ) *
                cubicPerronZeroNumer x (ρ - s) / (ρ - s) ^ 3‖ ≤
        C_p / Real.log x) :
    |∫ σ in (1 / 2 + (4 / 3 : ℝ) * (selbergLocalSigma T x t - 1 / 2))..2,
        (σ - 1 / 2) *
          ((-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re -
            (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
              ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
                (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re)| ≤
      3 * C_p / Real.log x +
        (selbergLocalSigma T x t - 1 / 2) ^ 2 *
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              selbergZeroWeight (selbergLocalSigma T x t - 1 / 2) |ρ.re - 1 / 2| (t - ρ.im) := by
  obtain ⟨_, hlog_pos, _, hx_pos, _⟩ := exp_sixteen_bounds hx_exp
  obtain ⟨_, _, hσ₁_gt, _, hσ₂_lt2⟩ := localSigma_pos_bounds (T := T) hx_exp t
  set u₁ : ℝ := selbergLocalSigma T x t - 1 / 2
  set σ₂ : ℝ := 1 / 2 + (4 / 3 : ℝ) * u₁
  have hσ₁_le_σ₂ : selbergLocalSigma T x t ≤ σ₂ := by dsimp [σ₂, u₁]; linarith
  have hζ_nz : ∀ σ : ℝ, riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := fun σ h0 ↦
    havoid _ h0 (by simp)
  set Z := RiemannZeta.zetaZerosInBox 0 (8 * T)
  have hZ_ne : ∀ ρ ∈ Z, t - ρ.im ≠ 0 := fun ρ hρ h0 ↦
    havoid ρ (RiemannZeta.mem_zetaZerosInBox.mp hρ).1 (sub_eq_zero.mp h0).symm
  have hc_ld := continuous_re_neg_logDeriv_zeta_horiz (by linarith : 1 ≤ t) hζ_nz
  have hc_D := continuous_re_cubicDirichletPoly_horiz x t
  let D_poly : ℝ → ℂ := fun σ ↦
    ∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
      ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
        (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)
  let p_zero : ℂ → ℝ → ℝ := fun ρ σ ↦
    (((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
      (cubicPerronZeroNumer x (ρ - ((σ : ℂ) + (t : ℂ) * I)) /
        (ρ - ((σ : ℂ) + (t : ℂ) * I)) ^ 3)).re
  let p_err : ℝ → ℝ := fun σ ↦
    ((-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re - (D_poly σ).re) -
      ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) * p_zero ρ σ
  have hc_pz : ∀ ρ ∈ Z, Continuous (p_zero ρ) := fun ρ hρ ↦ by
    have hne : ∀ σ : ℝ, ρ - ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := fun σ h0 ↦ by
      have := congrArg Complex.im h0; simp at this
      exact (hZ_ne ρ hρ) (by linarith)
    exact Complex.continuous_re.comp (continuous_const.mul
      ((continuous_cubicPerronZeroNumer_horiz hx_pos ρ t).div (by fun_prop)
        fun σ ↦ pow_ne_zero 3 (hne σ)))
  have hc_wpz : Continuous (fun σ : ℝ ↦ (σ - 1 / 2) * ∑ ρ ∈ Z,
      (RiemannZeta.zetaZeroOrder ρ : ℝ) * p_zero ρ σ) :=
    (by fun_prop : Continuous fun σ : ℝ ↦ σ - 1 / 2).mul
      (continuous_finsetSum _ fun ρ hρ ↦ continuous_const.mul (hc_pz ρ hρ))
  have hc_wperr : Continuous (fun σ : ℝ ↦ (σ - 1 / 2) * p_err σ) :=
    (by fun_prop : Continuous fun σ : ℝ ↦ σ - 1 / 2).mul
      ((hc_ld.sub hc_D).sub (continuous_finsetSum _ fun ρ hρ ↦
        continuous_const.mul (hc_pz ρ hρ)))
  have hsplit_r : ∀ σ : ℝ,
      (σ - 1 / 2) * ((-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re - (D_poly σ).re) =
        (σ - 1 / 2) * p_err σ +
          (σ - 1 / 2) * ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) * p_zero ρ σ := fun σ ↦ by
    dsimp [p_err]; ring
  change |∫ σ in σ₂..2,
    (σ - 1 / 2) * ((-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re - (D_poly σ).re)| ≤ _
  rw [intervalIntegral.integral_congr fun σ _ ↦ hsplit_r σ,
    intervalIntegral.integral_add (hc_wperr.intervalIntegrable (μ := volume) σ₂ 2)
      (hc_wpz.intervalIntegrable (μ := volume) σ₂ 2)]
  have hperr_int : |∫ σ in σ₂..2, (σ - 1 / 2) * p_err σ| ≤ 3 * C_p / Real.log x := by
    calc |∫ σ in σ₂..2, (σ - 1 / 2) * p_err σ|
        ≤ ∫ σ in σ₂..2, |(σ - 1 / 2) * p_err σ| :=
          intervalIntegral.abs_integral_le_integral_abs hσ₂_lt2.le
      _ ≤ ∫ _σ in σ₂..2, (3 / 2 : ℝ) * (C_p / Real.log x) := by
          refine intervalIntegral.integral_mono_on (μ := volume) hσ₂_lt2.le
            (hc_wperr.abs.intervalIntegrable (μ := volume) σ₂ 2) intervalIntegrable_const
            fun σ ⟨hlo, hhi⟩ ↦ ?_
          have hσ_gt : 1 / 2 < σ := lt_of_lt_of_le hσ₁_gt (hσ₁_le_σ₂.trans hlo)
          rw [abs_mul, abs_of_pos (by linarith)]
          have hp_bd := hperron ((σ : ℂ) + (t : ℂ) * I)
            (by rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]; linarith)
            (by rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]; linarith)
            (by simp; linarith) (by simp; linarith) (hζ_nz σ)
          have hp_eq : p_err σ =
              ((-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)) - D_poly σ -
                ((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) * ∑ ρ ∈ Z,
                  (RiemannZeta.zetaZeroOrder ρ : ℂ) *
                    cubicPerronZeroNumer x (ρ - ((σ : ℂ) + (t : ℂ) * I)) /
                    (ρ - ((σ : ℂ) + (t : ℂ) * I)) ^ 3).re := by
            dsimp [p_err, p_zero]
            simp only [Finset.mul_sum, Complex.re_sum]
            congr 1; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            have hmul_re : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z ↦ by
              rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            have hm : (RiemannZeta.zetaZeroOrder ρ : ℂ) =
                ((RiemannZeta.zetaZeroOrder ρ : ℝ) : ℂ) := by norm_cast
            have hr : ((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
                  ((RiemannZeta.zetaZeroOrder ρ : ℂ) *
                    cubicPerronZeroNumer x (ρ - ((σ : ℂ) + (t : ℂ) * I)) /
                    (ρ - ((σ : ℂ) + (t : ℂ) * I)) ^ 3) =
                (RiemannZeta.zetaZeroOrder ρ : ℂ) *
                  (((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
                    (cubicPerronZeroNumer x (ρ - ((σ : ℂ) + (t : ℂ) * I)) /
                      (ρ - ((σ : ℂ) + (t : ℂ) * I)) ^ 3)) := by ring
            rw [hr, hm, hmul_re, hmul_re, hmul_re]
          exact mul_le_mul (by linarith)
            ((hp_eq ▸ Complex.abs_re_le_norm _).trans hp_bd) (abs_nonneg _) (by norm_num)
      _ = (2 - σ₂) * ((3 / 2 : ℝ) * (C_p / Real.log x)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 3 * C_p / Real.log x := by
          have hs2 : 2 - σ₂ ≤ 3 / 2 := by
            have := (localSigma_pos_bounds (T := T) hx_exp t).1
            dsimp [σ₂, u₁]; linarith
          have hcp_nn : 0 ≤ C_p / Real.log x := by positivity
          calc (2 - σ₂) * ((3 / 2 : ℝ) * (C_p / Real.log x))
              ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) * (C_p / Real.log x)) :=
                mul_le_mul_of_nonneg_right hs2 (by positivity)
            _ ≤ 3 * (C_p / Real.log x) := by linarith
            _ = 3 * C_p / Real.log x := by ring
  have hpz_int : |∫ σ in σ₂..2, (σ - 1 / 2) * ∑ ρ ∈ Z,
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * p_zero ρ σ| ≤
      u₁ ^ 2 * ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
        selbergZeroWeight u₁ |ρ.re - 1 / 2| (t - ρ.im) := by
    have hrw : (fun σ : ℝ ↦ (σ - 1 / 2) * ∑ ρ ∈ Z,
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * p_zero ρ σ) =
        fun σ : ℝ ↦ ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
          ((σ - 1 / 2) * p_zero ρ σ) := by
      ext σ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hc_term : ∀ ρ ∈ Z, Continuous (fun σ : ℝ ↦
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((σ - 1 / 2) * p_zero ρ σ)) :=
      fun ρ hρ ↦ continuous_const.mul ((by fun_prop : Continuous fun σ : ℝ ↦ σ - 1 / 2).mul
        (hc_pz ρ hρ))
    rw [intervalIntegral.integral_congr fun σ _ ↦ congrFun hrw σ,
      intervalIntegral.integral_finsetSum fun ρ hρ ↦
        (hc_term ρ hρ).intervalIntegrable (μ := volume) σ₂ 2]
    calc |∑ ρ ∈ Z, ∫ σ in σ₂..2,
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((σ - 1 / 2) * p_zero ρ σ)|
        ≤ ∑ ρ ∈ Z, |∫ σ in σ₂..2,
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((σ - 1 / 2) * p_zero ρ σ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            (u₁ ^ 2 * selbergZeroWeight u₁ |ρ.re - 1 / 2| (t - ρ.im)) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            (abs_integral_cubic_zero_term_le hx_exp hρ (hZ_ne ρ hρ)) (Nat.cast_nonneg _)
      _ = u₁ ^ 2 * ∑ ρ ∈ Z, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            selbergZeroWeight u₁ |ρ.re - 1 / 2| (t - ρ.im) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact (abs_add_le _ _).trans (by linarith [hperr_int, hpz_int])

/-- **Pointwise critical-strip zero-absorption bound for `selbergCubicWeight`**: for `T ≥ 100`,
`x ∈ [exp 16, T ^ (1 / 6)]`, and zero-free `t ∈ [T, 2 * T]`, the critical-strip integral of
`(σ - 1 / 2) * ((-logDeriv ζ(σ + it)).re - (D_cub σ).re)` is bounded purely by `1 / log x`,
`(selbergLocalSigma T x t - 1 / 2) ^ 2 * log T`, and `(selbergLocalSigma T x t - 1 / 2) ^ 2 *
x ^ (8 * (selbergLocalSigma T x t - 1 / 2))` times the cubic Taylor Dirichlet polynomial series,
with zero off-critical zero remainder. -/
theorem exists_pointwise_strip_cubic_logDeriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 100 ≤ T → ∀ x ∈ Set.Icc (Real.exp 16) (T ^ (1 / 6 : ℝ)),
      ∀ t ∈ Set.Icc T (2 * T),
        (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) →
        |∫ σ in (1 / 2 : ℝ)..2,
            (σ - 1 / 2) *
              ((-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re -
                (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
                  ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
                    (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re)| ≤
          C * (1 / Real.log x +
            (selbergLocalSigma T x t - 1 / 2) ^ 2 * Real.log T +
            (selbergLocalSigma T x t - 1 / 2) ^ 2 *
              x ^ (8 * (selbergLocalSigma T x t - 1 / 2)) *
              (∑' k : ℕ, (1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖)) := by
  obtain ⟨C_p, hC_p, hperron⟩ := exists_cubic_perron_logDeriv_diff
  obtain ⟨C_h, hC_h, hhad⟩ := exists_truncated_hadamard_re_logDeriv
  refine ⟨128 * (C_p + C_h + 1), by positivity,
    fun T hT x ⟨hx_exp, hxT6⟩ t ⟨ht_lo, ht_hi⟩ havoid ↦ ?_⟩
  obtain ⟨_, hlog_pos, hx2, hx_pos, _⟩ := exp_sixteen_bounds hx_exp
  obtain ⟨hu₁_pos, _, _, hσ₁_lt, _⟩ := localSigma_pos_bounds (T := T) hx_exp t
  set u₁ : ℝ := selbergLocalSigma T x t - 1 / 2
  set σ₂ : ℝ := 1 / 2 + (4 / 3 : ℝ) * u₁
  have hu₁_lt1 : u₁ < 1 := by dsimp [u₁]; linarith
  have hu1_sq_le1 : u₁ ^ 2 ≤ 1 := by nlinarith [hu₁_pos, hu₁_lt1]
  have hζ_nz : ∀ σ : ℝ, riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := fun σ h0 ↦
    havoid _ h0 (by simp)
  have hc_integrand : Continuous (fun σ : ℝ ↦
      (σ - 1 / 2) *
        ((-logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re -
          (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
            ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
              (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)).re)) :=
    (by fun_prop : Continuous fun σ : ℝ ↦ σ - 1 / 2).mul
      ((continuous_re_neg_logDeriv_zeta_horiz (by linarith : 1 ≤ t) hζ_nz).sub
        (continuous_re_cubicDirichletPoly_horiz x t))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc_integrand.intervalIntegrable (μ := volume) (1 / 2) σ₂)
    (hc_integrand.intervalIntegrable (μ := volume) σ₂ 2)]
  have hp_spec : ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 2 → T - 1 ≤ s.im → s.im ≤ 2 * T + 1 →
      riemannZeta s ≠ 0 →
      ‖(-logDeriv riemannZeta s) -
          (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
            ((selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
              (n : ℂ) ^ s) -
          ((4 / (5 * (Real.log x) ^ 2) : ℝ) : ℂ) *
            ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
              (RiemannZeta.zetaZeroOrder ρ : ℂ) *
                cubicPerronZeroNumer x (ρ - s) / (ρ - s) ^ 3‖ ≤
        C_p / Real.log x := fun s h1 h2 h3 h4 h5 ↦ by
    simpa [cubicPerronZeroNumer] using hperron T hT x ⟨hx2, hxT6⟩ s h1 h2 h3 h4 h5
  have hh_spec := fun (σ : ℝ) (hσ : σ ∈ Set.Ioc (1 / 2 : ℝ) 2)
    (hnz : riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0) ↦
    hhad T hT σ hσ t ⟨by linarith, by linarith⟩ hnz
  have hleft := abs_integral_cubic_strip_left_le hC_h hT hx_exp ht_lo havoid hh_spec
  have hright := abs_integral_cubic_strip_right_le hC_p hT hx_exp ht_lo ht_hi havoid hp_spec
  have hw := selbergZeroWeight_cubic_sum_le hx_exp ht_lo ht_hi havoid hp_spec hh_spec
  set Q_sum : ℝ := ∑' k : ℕ, (1 / 2 : ℝ) ^ k * ‖selbergCubicTaylorPoly x k t‖
  have hQ_nn : 0 ≤ Q_sum := tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (norm_nonneg _)
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hW_scaled : 7 * u₁ ^ 2 *
      (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (8 * T),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) *
          selbergZeroWeight u₁ |ρ.re - 1 / 2| (t - ρ.im)) ≤
      112 * C_p * (1 / Real.log x) +
        112 * C_h * (u₁ ^ 2 * Real.log T) +
        112 * (u₁ ^ 2 * x ^ (8 * u₁) * Q_sum) := by
    have hmul := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 7 * u₁ ^ 2)
    have h1 : u₁ ^ 2 * (C_p / Real.log x) ≤ C_p * (1 / Real.log x) := by
      calc u₁ ^ 2 * (C_p / Real.log x)
          ≤ 1 * (C_p / Real.log x) := mul_le_mul_of_nonneg_right hu1_sq_le1 (by positivity)
        _ = C_p * (1 / Real.log x) := by ring
    have h2 : x ^ (6 * u₁) ≤ x ^ (8 * u₁) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3 : u₁ ^ 2 * (x ^ (6 * u₁) * Q_sum) ≤ u₁ ^ 2 * x ^ (8 * u₁) * Q_sum := by
      calc u₁ ^ 2 * (x ^ (6 * u₁) * Q_sum)
          ≤ u₁ ^ 2 * (x ^ (8 * u₁) * Q_sum) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hQ_nn) (sq_nonneg u₁)
        _ = u₁ ^ 2 * x ^ (8 * u₁) * Q_sum := by ring
    linarith [hmul, h1, h3]
  have hp1 : 0 ≤ 1 / Real.log x := by positivity
  have hp2 : 0 ≤ u₁ ^ 2 * Real.log T := mul_nonneg (sq_nonneg u₁) hlogT_nn
  have hp3 : 0 ≤ u₁ ^ 2 * x ^ (8 * u₁) * Q_sum :=
    mul_nonneg (mul_nonneg (sq_nonneg u₁) (Real.rpow_nonneg hx_pos.le _)) hQ_nn
  have h3cp : 3 * C_p / Real.log x = 3 * C_p * (1 / Real.log x) := by ring
  dsimp only [σ₂, u₁] at hW_scaled hp2 hp3 ⊢
  refine ((abs_add_le _ _).trans (add_le_add hleft hright)).trans ?_
  rw [h3cp]
  nlinarith [hW_scaled, mul_nonneg hC_p.le hp1, mul_nonneg hC_h.le hp1,
    mul_nonneg hC_p.le hp2, mul_nonneg hC_h.le hp2,
    mul_nonneg hC_p.le hp3, mul_nonneg hC_h.le hp3]

end PaperLib.LSeries
