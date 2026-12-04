module

public import PaperLib.Statistics.HighDimensional.PhaseRetrievalNets

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Wirtinger Flow Local Regularity for Complex-Gaussian Phase Retrieval

Unconditional proofs under standard Lean axioms of the Candès--Li--Soltanolkotabi local
regularity condition for Wirtinger flow on complex Euclidean spaces under i.i.d. standard
proper complex Gaussian measurements: uniform local curvature (`wirtinger_local_curvature_unit`),
deterministic moderate-sample local smoothness (`wirtinger_local_smoothness_moderate_m`),
large-sample fourth-tensor regularity (`wirtinger_local_regularity_large_m`), and the combined
local regularity theorem (`wirtinger_local_regularity_theorem`).

## Main results

* `PaperLib.Optimization.wirtinger_local_curvature_unit`,
  `PaperLib.Optimization.wirtinger_local_smoothness_moderate_m`,
  `PaperLib.Optimization.wirtinger_local_regularity_large_m`,
  `PaperLib.Optimization.wirtinger_local_regularity_theorem`.

## References

* Emmanuel J. Candès, Xiaodong Li, and Mahdi Soltanolkotabi, *Phase retrieval via Wirtinger flow:
  theory and algorithms*, IEEE Trans. Inform. Theory 61 (2015), no. 4, 1985–2007.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Optimization ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

namespace PaperLib.Optimization

/-! ### 1. Elementary Measure, Exponential, and Phase-Rotation Helpers -/

section Helpers

private lemma real_smul_euclidean {ι : Type*} (r : ℝ) (x : EuclideanSpace ℂ ι) :
    r • x = (r : ℂ) • x := by ext i; simp [Complex.real_smul]

private lemma measureReal_univ_sub_le_of_union {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {A B : Set α} {p : ℝ} (hcov : ∀ x, x ∈ A ∨ x ∈ B)
    (hB : P.real B ≤ p) : 1 - p ≤ P.real A := by
  linarith [probReal_univ.symm.trans_le
    ((measureReal_mono fun x _ ↦ hcov x).trans (measureReal_union_le (μ := P) A B))]

private lemma measureReal_compl_le_of_one_sub_le {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {A : Set α} (hA : MeasurableSet A) {p : ℝ}
    (h : 1 - p ≤ P.real A) : P.real Aᶜ ≤ p := by
  rw [measureReal_compl hA, probReal_univ]; linarith

private lemma exp_neg_mul_le_div_sq {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Real.exp (-c * x) ≤ (4 / c ^ 2) / x ^ 2 := by
  have h1 : c * x / 2 ≤ Real.exp (c * x / 2) := by linarith [Real.add_one_le_exp (c * x / 2)]
  have hsq : (c * x / 2) ^ 2 ≤ Real.exp (c * x) := by
    have h2 : (c * x / 2) ^ 2 ≤ (Real.exp (c * x / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (c * x / 2) = c * x by ring] at h2
  rw [show -c * x = -(c * x) by ring, Real.exp_neg]
  exact (inv_anti₀ (by positivity) hsq).trans_eq (by field_simp [hc.ne', hx.ne']; ring)

private lemma exp_neg_eight_mul_le : (125 / 4 : ℝ) * Real.exp (-8) ≤ 1 / 20 := by
  have he8 : (5 / 2 : ℝ) ^ 8 < Real.exp 8 := by
    have hpow := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (5 / 2 : ℝ) < Real.exp 1)
      (by norm_num : (0 : ℝ) ≤ 5 / 2) (by norm_num : 8 ≠ 0)
    rwa [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * 1 = 8 by norm_num] at hpow
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 8)]
  linarith [show (625 : ℝ) ≤ (5 / 2 : ℝ) ^ 8 by norm_num]

private lemma half_lt_log_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
    have hsq : (Real.exp (1 / 2)) ^ 2 < 4 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  exact hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

private lemma one_le_log_of_300_le {n : ℕ} (hn : 300 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  rw [Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < n)]
  have hnR : (300 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [Real.exp_one_lt_d9]

private lemma norm_exp_neg_mul_I (φ : ℝ) : ‖Complex.exp (-(φ : ℂ) * Complex.I)‖ = 1 := by
  simpa only [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-φ)

private lemma phase_aligned_im_eq_zero {n : ℕ} {x x_s : EuclideanSpace ℂ (Fin n)} {φ : ℝ}
    (hφ : ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s) :
    (⟪x_s, Complex.exp (-(φ : ℂ) * Complex.I) •
      (x - Complex.exp ((φ : ℂ) * Complex.I) • x_s)⟫_ℂ).im = 0 := by
  let e : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  let e_inv : ℂ := Complex.exp (-(φ : ℂ) * Complex.I)
  have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have he_mul : e_inv * e = 1 := by dsimp only [e, e_inv]; rw [← Complex.exp_add]; simp
  have hsq1 : ‖x - e • x_s‖ ^ 2 = ‖x‖ ^ 2 + ‖x_s‖ ^ 2 - 2 * (e * ⟪x, x_s⟫_ℂ).re := by
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, he_norm, one_mul, RCLike.re_to_complex]; ring
  have hsq2 : ‖x - e • x_s‖ ^ 2 = ‖x‖ ^ 2 + ‖x_s‖ ^ 2 - 2 * ‖⟪x, x_s⟫_ℂ‖ := by
    rw [hφ, phaseDist_sq]
  have hre : (e * ⟪x, x_s⟫_ℂ).re = ‖e * ⟪x, x_s⟫_ℂ‖ := by
    rw [norm_mul, he_norm, one_mul]; linarith
  have him0 : (e * ⟪x, x_s⟫_ℂ).im = 0 := by
    have hns : (e * ⟪x, x_s⟫_ℂ).re ^ 2 + (e * ⟪x, x_s⟫_ℂ).im ^ 2 = ‖e * ⟪x, x_s⟫_ℂ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [sq_nonneg (e * ⟪x, x_s⟫_ℂ).im]
  have hconj : star e = e_inv := by
    dsimp only [e, e_inv]; rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal, Complex.conj_I]
  have hinner : ⟪x_s, e_inv • (x - e • x_s)⟫_ℂ = star (e * ⟪x, x_s⟫_ℂ) - ((‖x_s‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, inner_sub_right, inner_smul_right, mul_sub, ← mul_assoc, he_mul, one_mul,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow, star_mul,
      hconj, Complex.star_def, inner_conj_symm, mul_comm]
  rw [hinner, Complex.sub_im, Complex.star_def, Complex.conj_im, him0, Complex.ofReal_im]; norm_num

private lemma phaseQuarticGrad_unit_smul {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (b : Fin m → ℝ) {c : ℂ} (hc : ‖c‖ = 1) (x : EuclideanSpace ℂ (Fin n)) :
    phaseQuarticGrad v b (c • x) = c • phaseQuarticGrad v b x := by
  rw [phaseQuarticGrad_def, phaseQuarticGrad_def, real_smul_euclidean (1 / (m : ℝ)),
    real_smul_euclidean (1 / (m : ℝ)), smul_comm c ((1 / (m : ℝ) : ℝ) : ℂ)]
  congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, norm_mul, hc, one_mul, real_smul_euclidean, real_smul_euclidean]
  simp only [smul_smul]; congr 1; ring

private lemma phase_rotate_grad_eq {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n))
    (x_s x : EuclideanSpace ℂ (Fin n)) (φ : ℝ) :
    let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
    let h := x - Complex.exp ((φ : ℂ) * Complex.I) • x_s
    let h' := Complex.exp (-(φ : ℂ) * Complex.I) • h
    (⟪h, phaseQuarticGrad v b x⟫_ℂ).re =
      (1 / (m : ℝ)) * ∑ k : Fin m, wirtingerQuadTerm (v k) x_s h' ∧
    ‖phaseQuarticGrad v b x‖ = ‖phaseQuarticGrad v b (x_s + h')‖ ∧
    ∀ k : Fin m, ‖⟪v k, h⟫_ℂ‖ = ‖⟪v k, h'⟫_ℂ‖ := by
  intro b h h'
  let e : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  let e_inv : ℂ := Complex.exp (-(φ : ℂ) * Complex.I)
  have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have he_mul : e * e_inv = 1 := by dsimp only [e, e_inv]; rw [← Complex.exp_add]; simp
  have hh : h = e • h' := by dsimp only [h', e, e_inv]; rw [smul_smul, he_mul, one_smul]
  have hx : x = e • (x_s + h') := by rw [smul_add, ← hh]; dsimp only [h, e]; abel
  have hgrad : phaseQuarticGrad v b x = e • phaseQuarticGrad v b (x_s + h') := by
    rw [hx, phaseQuarticGrad_unit_smul v b he_norm]
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · rw [hh, hgrad, inner_smul_left, inner_smul_right]
    have hstar : starRingEnd ℂ e * e = 1 := by rw [Complex.conj_mul', he_norm]; simp
    rw [← mul_assoc, hstar, one_mul]
    exact re_inner_sub_wirtingerGrad_eq v x_s h'
  · rw [hgrad, norm_smul, he_norm, one_mul]
  · rw [hh, inner_smul_right, norm_mul, he_norm, one_mul]

end Helpers

/-! ### 2. Uniform Local Curvature (`wirtinger_local_curvature_unit`) -/

section LocalCurvature

private def realInnerSubspace {n : ℕ} (x_s : EuclideanSpace ℂ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℂ (Fin n)) where
  carrier := {y | (⟪x_s, y⟫_ℂ).im = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (⟪x_s, a⟫_ℂ).im = 0 at ha; change (⟪x_s, b⟫_ℂ).im = 0 at hb
    change (⟪x_s, a + b⟫_ℂ).im = 0; rw [inner_add_right, Complex.add_im]; linarith
  smul_mem' c {a} ha := by
    change (⟪x_s, a⟫_ℂ).im = 0 at ha; change (⟪x_s, c • a⟫_ℂ).im = 0
    rw [real_smul_euclidean, inner_smul_right, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, ha, mul_zero, add_zero]

private lemma pointwise_wirtinger_cutoff_lower_bound {d t r g2 ψ : ℝ}
    (hd0 : 0 ≤ d) (hd8 : d ≤ 1 / 8) (hr : 0 ≤ r) (ht2 : t ^ 2 ≤ g2 * r)
    (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) :
    ψ * (2 * t ^ 2 - (3 / 8 : ℝ) * |t| * r + (1 / 2 : ℝ) * g2 * r) - (1 / 2 : ℝ) * g2 * r ≤
      2 * t ^ 2 + 3 * d * t * r + (9 / 10 : ℝ) * d ^ 2 * r ^ 2 := by
  by_cases hH : 2 * t ^ 2 - (3 / 8 : ℝ) * |t| * r + (1 / 2 : ℝ) * g2 * r ≤ 0
  · have h1 := mul_nonpos_of_nonneg_of_nonpos hψ0 hH
    nlinarith [sq_nonneg (d * r + (5 / 3 : ℝ) * t)]
  · push Not at hH
    have h1 := mul_le_of_le_one_left hH.le hψ1
    have hdt : -(3 / 8 : ℝ) * |t| * r ≤ 3 * d * t * r := by
      have hle := mul_le_mul_of_nonneg_left (neg_abs_le t) (show 0 ≤ 3 * d * r by positivity)
      have h8 := mul_le_mul_of_nonneg_right hd8 (show 0 ≤ 3 * (|t| * r) by positivity)
      linarith
    nlinarith [sq_nonneg (d * r)]

private lemma cutoff_curvature_abs_le (a u : ℂ) :
    |phaseCutoff 4 (‖u‖ ^ 2) *
      (2 * ((a * star u).re) ^ 2 - (3 / 8 : ℝ) * |(a * star u).re| * ‖u‖ ^ 2 +
        (1 / 2 : ℝ) * ‖a‖ ^ 2 * ‖u‖ ^ 2)| ≤ 160 * (1 + ‖a‖ ^ 2) := by
  set t := (a * star u).re; set r := ‖u‖ ^ 2; set g2 := ‖a‖ ^ 2
  by_cases hr : 32 ≤ r
  · rw [phaseCutoff_eq_zero_of_ge (by norm_num) (by linarith), zero_mul, abs_zero]; positivity
  · push Not at hr
    have htn : |t| ≤ ‖a‖ * ‖u‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    have ht2 : t ^ 2 ≤ g2 * r := by
      simpa only [sq_abs, mul_pow, g2, r] using pow_le_pow_left₀ (abs_nonneg t) htn 2
    have htr : |t| * r ≤ 128 * (1 + g2) := by
      have h32 : t ^ 2 ≤ 32 * g2 := by nlinarith [sq_nonneg ‖a‖]
      have h4 : |t| ≤ 4 * (1 + g2) := by nlinarith [sq_abs t, h32, sq_nonneg (g2 - 1), abs_nonneg t]
      nlinarith [abs_nonneg t, sq_nonneg ‖u‖]
    have hH : |2 * t ^ 2 - (3 / 8 : ℝ) * |t| * r + (1 / 2 : ℝ) * g2 * r| ≤ 160 * (1 + g2) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg t, abs_nonneg t, sq_nonneg ‖u‖, sq_nonneg ‖a‖]
    rw [abs_mul, abs_of_nonneg (phaseCutoff_nonneg 4 r)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (phaseCutoff_le_one 4 r)).trans hH

private lemma cutoff_curvature_lipschitz (a u₁ u₂ : ℂ) :
    |phaseCutoff 4 (‖u₁‖ ^ 2) *
        (2 * ((a * star u₁).re) ^ 2 - (3 / 8 : ℝ) * |(a * star u₁).re| * ‖u₁‖ ^ 2 +
          (1 / 2 : ℝ) * ‖a‖ ^ 2 * ‖u₁‖ ^ 2) -
      phaseCutoff 4 (‖u₂‖ ^ 2) *
        (2 * ((a * star u₂).re) ^ 2 - (3 / 8 : ℝ) * |(a * star u₂).re| * ‖u₂‖ ^ 2 +
          (1 / 2 : ℝ) * ‖a‖ ^ 2 * ‖u₂‖ ^ 2)| ≤ 250 * (1 + ‖a‖ ^ 2) * ‖u₁ - u₂‖ := by
  let f : ℂ → ℝ := fun u ↦ phaseCutoff 4 (‖u‖ ^ 2) *
    (2 * ((a * star u).re) ^ 2 - (3 / 8 : ℝ) * |(a * star u).re| * ‖u‖ ^ 2 +
      (1 / 2 : ℝ) * ‖a‖ ^ 2 * ‖u‖ ^ 2)
  change |f u₁ - f u₂| ≤ 250 * (1 + ‖a‖ ^ 2) * ‖u₁ - u₂‖
  refine lipschitz_of_zero_outside_closedBall (R₀ := 6) (by norm_num) (by positivity)
    (fun u hu ↦ by
      dsimp only [f]; rw [phaseCutoff_eq_zero_of_ge (by norm_num) (by nlinarith), zero_mul])
    (fun z₁ z₂ hz₁ hz₂ ↦ ?_) u₁ u₂
  set t₁ := (a * star z₁).re; set t₂ := (a * star z₂).re
  set r₁ := ‖z₁‖ ^ 2; set r₂ := ‖z₂‖ ^ 2
  set ψ₁ := phaseCutoff 4 r₁; set ψ₂ := phaseCutoff 4 r₂
  set H₁ := 2 * t₁ ^ 2 - (3 / 8 : ℝ) * |t₁| * r₁ + (1 / 2 : ℝ) * ‖a‖ ^ 2 * r₁
  set H₂ := 2 * t₂ ^ 2 - (3 / 8 : ℝ) * |t₂| * r₂ + (1 / 2 : ℝ) * ‖a‖ ^ 2 * r₂
  have ht1 : |t₁| ≤ 6 * ‖a‖ :=
    ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])).trans
      (by nlinarith [norm_nonneg a])
  have ht2 : |t₂| ≤ 6 * ‖a‖ :=
    ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])).trans
      (by nlinarith [norm_nonneg a])
  have ht_diff : |t₁ - t₂| ≤ ‖a‖ * ‖z₁ - z₂‖ := by
    rw [show t₁ - t₂ = (a * star (z₁ - z₂)).re by
      dsimp only [t₁, t₂]; rw [star_sub, mul_sub, Complex.sub_re]]
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  have hr_diff : |r₁ - r₂| ≤ 12 * ‖z₁ - z₂‖ := by
    rw [show r₁ - r₂ = (‖z₁‖ - ‖z₂‖) * (‖z₁‖ + ‖z₂‖) by dsimp only [r₁, r₂]; ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z₁‖ + ‖z₂‖)]
    nlinarith [abs_norm_sub_norm_le z₁ z₂, norm_nonneg z₁, norm_nonneg z₂, norm_nonneg (z₁ - z₂)]
  have hψ_diff : |ψ₁ - ψ₂| ≤ (3 / 4 : ℝ) * ‖z₁ - z₂‖ := by
    linarith [abs_phaseCutoff_sub_le (M := 4) (by norm_num) r₁ r₂]
  have ha_le : 2 * ‖a‖ ≤ 1 + ‖a‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - 1)]
  have hr1_le : r₁ ≤ 36 := by dsimp only [r₁]; nlinarith [norm_nonneg z₁]
  have hH1 : |H₁| ≤ 131 * (1 + ‖a‖ ^ 2) := by
    have ht1_sq : t₁ ^ 2 ≤ 36 * ‖a‖ ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg t₁) ht1 2; rw [sq_abs] at h; linarith
    have htr1 : |t₁| * r₁ ≤ 108 * (1 + ‖a‖ ^ 2) := by
      have h := mul_le_mul ht1 hr1_le (sq_nonneg ‖z₁‖) (by positivity); linarith
    dsimp only [H₁]; rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t₁, abs_nonneg t₁, sq_nonneg ‖z₁‖, sq_nonneg ‖a‖]
  have hH_diff : |H₁ - H₂| ≤ 60 * (1 + ‖a‖ ^ 2) * ‖z₁ - z₂‖ := by
    have hsq_diff : |t₁ ^ 2 - t₂ ^ 2| ≤ 12 * ‖a‖ ^ 2 * ‖z₁ - z₂‖ := by
      rw [show t₁ ^ 2 - t₂ ^ 2 = (t₁ - t₂) * (t₁ + t₂) by ring, abs_mul]
      have hsum : |t₁ + t₂| ≤ 12 * ‖a‖ := (abs_add_le t₁ t₂).trans (by linarith)
      exact (mul_le_mul ht_diff hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have habs_tr : abs (|t₁| * r₁ - |t₂| * r₂) ≤ 54 * (1 + ‖a‖ ^ 2) * ‖z₁ - z₂‖ := by
      rw [show |t₁| * r₁ - |t₂| * r₂ = (|t₁| - |t₂|) * r₁ + |t₂| * (r₁ - r₂) by ring]
      have h1 : abs ((|t₁| - |t₂|) * r₁) ≤ 36 * ‖a‖ * ‖z₁ - z₂‖ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖z₁‖)]
        exact (mul_le_mul ((abs_abs_sub_abs_le_abs_sub t₁ t₂).trans ht_diff) hr1_le
          (sq_nonneg _) (by positivity)).trans_eq (by ring)
      have h2 : abs (|t₂| * (r₁ - r₂)) ≤ 72 * ‖a‖ * ‖z₁ - z₂‖ := by
        rw [abs_mul, abs_abs]
        exact (mul_le_mul ht2 hr_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have h3 := (abs_add_le ((|t₁| - |t₂|) * r₁) (|t₂| * (r₁ - r₂))).trans (add_le_add h1 h2)
      nlinarith [norm_nonneg (z₁ - z₂)]
    have hg_diff : |‖a‖ ^ 2 * r₁ - ‖a‖ ^ 2 * r₂| ≤ 12 * ‖a‖ ^ 2 * ‖z₁ - z₂‖ := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ‖a‖)]; nlinarith [sq_nonneg ‖a‖]
    rw [show H₁ - H₂ = 2 * (t₁ ^ 2 - t₂ ^ 2) - (3 / 8 : ℝ) * (|t₁| * r₁ - |t₂| * r₂) +
        (1 / 2 : ℝ) * (‖a‖ ^ 2 * r₁ - ‖a‖ ^ 2 * r₂) by dsimp only [H₁, H₂]; ring]
    have h1 := abs_add_le (2 * (t₁ ^ 2 - t₂ ^ 2) - (3 / 8 : ℝ) * (|t₁| * r₁ - |t₂| * r₂))
      ((1 / 2 : ℝ) * (‖a‖ ^ 2 * r₁ - ‖a‖ ^ 2 * r₂))
    have h2 := abs_sub (2 * (t₁ ^ 2 - t₂ ^ 2)) ((3 / 8 : ℝ) * (|t₁| * r₁ - |t₂| * r₂))
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1 h2
    nlinarith [norm_nonneg (z₁ - z₂), sq_nonneg ‖a‖]
  rw [show f z₁ - f z₂ = (ψ₁ - ψ₂) * H₁ + ψ₂ * (H₁ - H₂) by dsimp only [f, ψ₁, ψ₂, H₁, H₂]; ring]
  have htri := abs_add_le ((ψ₁ - ψ₂) * H₁) (ψ₂ * (H₁ - H₂))
  rw [abs_mul, abs_mul, abs_of_nonneg (phaseCutoff_nonneg 4 r₂)] at htri
  have hterm1 : |ψ₁ - ψ₂| * |H₁| ≤ (3 / 4 : ℝ) * 131 * (1 + ‖a‖ ^ 2) * ‖z₁ - z₂‖ :=
    (mul_le_mul hψ_diff hH1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm2 : ψ₂ * |H₁ - H₂| ≤ 60 * (1 + ‖a‖ ^ 2) * ‖z₁ - z₂‖ :=
    (mul_le_of_le_one_left (abs_nonneg _) (phaseCutoff_le_one 4 r₂)).trans hH_diff
  nlinarith [mul_nonneg (show 0 ≤ 1 + ‖a‖ ^ 2 by positivity) (norm_nonneg (z₁ - z₂))]

private lemma integral_re_sq_properComplexGaussian {n : ℕ}
    {x_s y : EuclideanSpace ℂ (Fin n)} (hxs : ‖x_s‖ = 1) (hy : ‖y‖ = 1)
    (him : (⟪x_s, y⟫_ℂ).im = 0) :
    let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
    Integrable (fun z : Fin n → ℂ ↦
      ((⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re) ^ 2) μ ∧
    (1 / 2 : ℝ) ≤ ∫ z : Fin n → ℂ,
      ((⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re) ^ 2 ∂μ := by
  intro μ
  have hpt (z : Fin n → ℂ) :
      ((⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re) ^ 2 =
        (1 / 2 : ℝ) * (⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ *
          ⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ).re +
        (1 / 2 : ℝ) * (⟪x_s, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ *
          ⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪y, WithLp.toLp 2 z⟫_ℂ).re := by
    rw [show ⟪WithLp.toLp 2 z, x_s⟫_ℂ = star ⟪x_s, WithLp.toLp 2 z⟫_ℂ by
        rw [Complex.star_def, inner_conj_symm],
      show star ⟪WithLp.toLp 2 z, y⟫_ℂ = ⟪y, WithLp.toLp 2 z⟫_ℂ by
        rw [Complex.star_def, inner_conj_symm]]
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hf1 := four_inner_properComplexGaussianMeasure y x_s y x_s
  have hf2 := four_inner_properComplexGaussianMeasure x_s x_s y y
  have hi1 : Integrable (fun z ↦ (⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ *
      ⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ).re) μ := by
    simpa only [RCLike.re_eq_complex_re] using hf1.1.re
  have hi2 : Integrable (fun z ↦ (⟪x_s, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ *
      ⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪y, WithLp.toLp 2 z⟫_ℂ).re) μ := by
    simpa only [RCLike.re_eq_complex_re] using hf2.1.re
  have heq1 := by simpa only [RCLike.re_eq_complex_re, hf1.2] using integral_re hf1.1
  have heq2 := by simpa only [RCLike.re_eq_complex_re, hf2.2] using integral_re hf2.1
  simp_rw [hpt]
  refine ⟨(hi1.const_mul _).add (hi2.const_mul _), ?_⟩
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    heq1, heq2]
  have hyx_im : (⟪y, x_s⟫_ℂ).im = 0 := by rw [← inner_conj_symm y x_s, Complex.conj_im, him]; simp
  have h1 : (⟪y, x_s⟫_ℂ * ⟪y, x_s⟫_ℂ + ⟪y, x_s⟫_ℂ * ⟪y, x_s⟫_ℂ).re = 2 * (⟪y, x_s⟫_ℂ).re ^ 2 := by
    simp only [Complex.add_re, Complex.mul_re, hyx_im, mul_zero, sub_zero]; ring
  have h2 : (⟪x_s, x_s⟫_ℂ * ⟪y, y⟫_ℂ + ⟪x_s, y⟫_ℂ * ⟪y, x_s⟫_ℂ).re = 1 + ‖⟪x_s, y⟫_ℂ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hxs, hy,
      ← inner_conj_symm y x_s, Complex.mul_conj']; simp [← Complex.ofReal_pow]
  rw [h1, h2]; nlinarith [sq_nonneg (⟪y, x_s⟫_ℂ).re, sq_nonneg ‖⟪x_s, y⟫_ℂ‖]

private lemma integral_cutoff_curvature_lower_bound {n : ℕ}
    {x_s y : EuclideanSpace ℂ (Fin n)} (hxs : ‖x_s‖ = 1) (hy : ‖y‖ = 1)
    (him : (⟪x_s, y⟫_ℂ).im = 0) :
    let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
    (1 / 2 : ℝ) * (1 + ‖⟪x_s, y⟫_ℂ‖ ^ 2) + 23 / 40 ≤
      ∫ z : Fin n → ℂ,
        phaseCutoff 4 (‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ ^ 2) *
          (2 * ((⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re) ^ 2 -
            (3 / 8 : ℝ) * |(⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re| *
              ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ ^ 2 +
            (1 / 2 : ℝ) * ‖⟪WithLp.toLp 2 z, x_s⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ ^ 2) ∂μ := by
  intro μ
  let t : (Fin n → ℂ) → ℝ := fun z ↦ (⟪WithLp.toLp 2 z, x_s⟫_ℂ * star ⟪WithLp.toLp 2 z, y⟫_ℂ).re
  let r : (Fin n → ℂ) → ℝ := fun z ↦ ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ ^ 2
  let g2 : (Fin n → ℂ) → ℝ := fun z ↦ ‖⟪WithLp.toLp 2 z, x_s⟫_ℂ‖ ^ 2
  let H : (Fin n → ℂ) → ℝ := fun z ↦
    2 * (t z) ^ 2 - (3 / 8 : ℝ) * |t z| * r z + (1 / 2 : ℝ) * g2 z * r z
  let G : (Fin n → ℂ) → ℝ := fun z ↦ phaseCutoff 4 (r z) * H z
  let E : (Fin n → ℂ) → ℝ := fun z ↦ (1 - phaseCutoff 4 (r z)) * H z
  change (1 / 2 : ℝ) * (1 + ‖⟪x_s, y⟫_ℂ‖ ^ 2) + 23 / 40 ≤ ∫ z, G z ∂μ
  have hg2r_eq (z : Fin n → ℂ) : g2 z * r z =
      (⟪x_s, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ *
        ⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪y, WithLp.toLp 2 z⟫_ℂ).re := by
    dsimp only [g2, r]
    rw [norm_inner_symm (WithLp.toLp 2 z) x_s, norm_inner_symm (WithLp.toLp 2 z) y]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hf_g2r := four_inner_properComplexGaussianMeasure x_s x_s y y
  have hi_g2r : Integrable (fun z ↦ g2 z * r z) μ := by
    simp_rw [hg2r_eq]; simpa only [RCLike.re_eq_complex_re] using hf_g2r.1.re
  have hint_g2r : ∫ z, g2 z * r z ∂μ = 1 + ‖⟪x_s, y⟫_ℂ‖ ^ 2 := by
    simp_rw [hg2r_eq]
    have hre : ∫ z : Fin n → ℂ, (⟪x_s, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ *
        ⟪y, WithLp.toLp 2 z⟫_ℂ * star ⟪y, WithLp.toLp 2 z⟫_ℂ).re ∂μ =
        (⟪x_s, x_s⟫_ℂ * ⟪y, y⟫_ℂ + ⟪x_s, y⟫_ℂ * ⟪y, x_s⟫_ℂ).re := by
      simpa only [RCLike.re_eq_complex_re, hf_g2r.2] using integral_re hf_g2r.1
    rw [hre, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hxs, hy,
      ← inner_conj_symm y x_s, Complex.mul_conj']
    simp [← Complex.ofReal_pow]
  have ht2_res := integral_re_sq_properComplexGaussian hxs hy him
  have hi_t2 : Integrable (fun z ↦ (t z) ^ 2) μ := ht2_res.1
  have hr2_res : Integrable (fun z ↦ (r z) ^ 2) μ ∧ ∫ z, (r z) ^ 2 ∂μ = 2 := by
    have h := norm_inner_even_pow_gaussian hy 2
    have heq : (fun z : Fin n → ℂ ↦ (r z) ^ 2) =
        (fun z : Fin n → ℂ ↦ (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2) := funext fun z ↦ by
      dsimp only [r]; rw [norm_inner_symm]
    rw [heq]; exact ⟨h.1, by rw [h.2]; norm_num [Nat.factorial]⟩
  have hi_tr : Integrable (fun z ↦ |t z| * r z) μ := by
    refine Integrable.mono' (hi_t2.add (hr2_res.1.const_mul (1 / 4 : ℝ)))
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    exact le_of_sub_nonneg (by
      change 0 ≤ (t z) ^ 2 + (1 / 4 : ℝ) * (r z) ^ 2 - |t z| * r z
      nlinarith [sq_nonneg (|t z| - r z / 2), sq_abs (t z)])
  have hi_main : Integrable (fun z ↦ 2 * (t z) ^ 2 - (3 / 8 : ℝ) * |t z| * r z) μ := by
    convert (hi_t2.const_mul 2).sub (hi_tr.const_mul (3 / 8 : ℝ)) using 1; ext z; simp [mul_assoc]
  have hi_H : Integrable H μ := by
    convert hi_main.add (hi_g2r.const_mul (1 / 2 : ℝ)) using 1; ext z; simp [H, mul_assoc]
  have hi_G : Integrable G μ := by
    have hi_g2 : Integrable g2 μ := by
      convert (norm_inner_even_pow_gaussian hxs 1).1 using 1; ext z; simp [g2, norm_inner_symm]
    refine Integrable.mono' (((integrable_const (1 : ℝ)).add hi_g2).const_mul 160)
      (Continuous.aestronglyMeasurable (by simp_rw [G, H, t, r, g2, phaseCutoff_def]; fun_prop))
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simpa only [Real.norm_eq_abs, Pi.add_apply, G, H, t, r, g2] using
      cutoff_curvature_abs_le (⟪WithLp.toLp 2 z, x_s⟫_ℂ) (⟪WithLp.toLp 2 z, y⟫_ℂ)
  have hi_E : Integrable E μ := by
    convert hi_H.sub hi_G using 1; ext z; simp only [Pi.sub_apply, E, G]; ring
  have hmain : (5 / 8 : ℝ) ≤ ∫ z, (2 * (t z) ^ 2 - (3 / 8 : ℝ) * |t z| * r z) ∂μ := by
    have hi_lb : Integrable (fun z ↦ (13 / 8 : ℝ) * (t z) ^ 2 - (3 / 32 : ℝ) * (r z) ^ 2) μ :=
      (hi_t2.const_mul _).sub (hr2_res.1.const_mul _)
    have hmono := integral_mono hi_lb hi_main fun z ↦ by
      nlinarith [sq_nonneg (|t z| - r z / 2), sq_abs (t z)]
    rw [integral_sub (hi_t2.const_mul _) (hr2_res.1.const_mul _),
      integral_const_mul, integral_const_mul, hr2_res.2] at hmono
    linarith [ht2_res.2]
  have htrunc : ∫ z, E z ∂μ ≤ 1 / 20 := by
    let S : Set (Fin n → ℂ) := {z | 16 < r z}
    have hS_meas : MeasurableSet S := (isOpen_lt continuous_const (by fun_prop)).measurableSet
    have hg4 := norm_inner_even_pow_gaussian hxs 4
    have hr4 := norm_inner_even_pow_gaussian hy 4
    have hg4_eq : (fun z ↦ (g2 z) ^ 4) = fun z ↦ (‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 := by
      ext z; simp [g2, norm_inner_symm]
    have hr4_eq : (fun z ↦ (r z) ^ 4) = fun z ↦ (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 := by
      ext z; simp [r, norm_inner_symm]
    have hi_g4 : Integrable (fun z ↦ (g2 z) ^ 4) μ := hg4_eq ▸ hg4.1
    have hi_r4 : Integrable (fun z ↦ (r z) ^ 4) μ := hr4_eq ▸ hr4.1
    have hi_ind : Integrable (S.indicator fun _ : Fin n → ℂ ↦ (1 : ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hS_meas
    let U : (Fin n → ℂ) → ℝ := fun z ↦
      (5 / 2 : ℝ) * ((Real.exp (-8) / 4) * ((g2 z) ^ 4 + (r z) ^ 4) +
        (Real.exp 8 / 2) * S.indicator (fun _ ↦ (1 : ℝ)) z)
    have hi_U : Integrable U μ :=
      (((hi_g4.add hi_r4).const_mul _).add (hi_ind.const_mul _)).const_mul _
    have hpt_E (z : Fin n → ℂ) : E z ≤ U z := by
      have hU_nn : 0 ≤ U z := by
        have h1 := Set.indicator_nonneg (s := S) (f := fun _ : Fin n → ℂ ↦ (1 : ℝ))
          (fun _ _ ↦ zero_le_one) z
        dsimp only [U]; positivity
      by_cases hz : r z ≤ 16
      · dsimp only [E]
        rw [phaseCutoff_eq_one_of_le (by norm_num) (by linarith), sub_self, zero_mul]; exact hU_nn
      · push Not at hz
        have htn : (t z) ^ 2 ≤ g2 z * r z := by
          have h1 : |t z| ≤ ‖⟪WithLp.toLp 2 z, x_s⟫_ℂ‖ * ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖ :=
            (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
          simpa only [sq_abs, mul_pow, g2, r] using pow_le_pow_left₀ (abs_nonneg (t z)) h1 2
        have hH_le : H z ≤ (5 / 2 : ℝ) * (g2 z * r z) := by
          dsimp only [H]
          linarith [mul_nonneg (abs_nonneg (t z)) (sq_nonneg ‖⟪WithLp.toLp 2 z, y⟫_ℂ‖)]
        have hE_le : E z ≤ (5 / 2 : ℝ) * (g2 z * r z) := by
          dsimp only [E]
          have hcut0 : 0 ≤ 1 - phaseCutoff 4 (r z) := by linarith [phaseCutoff_le_one 4 (r z)]
          have hcut1 : 1 - phaseCutoff 4 (r z) ≤ 1 := by linarith [phaseCutoff_nonneg 4 (r z)]
          exact (mul_le_mul_of_nonneg_left hH_le hcut0).trans
            ((mul_le_mul_of_nonneg_right hcut1 (by positivity)).trans_eq (one_mul _))
        have hyoung : g2 z * r z ≤ (Real.exp (-8) / 4) * ((g2 z) ^ 4 + (r z) ^ 4) +
            Real.exp 8 / 2 := by
          have hexp1 : Real.exp (-4) * Real.exp 4 = 1 := by rw [← Real.exp_add]; norm_num
          have hs1 : (Real.exp (-4)) ^ 2 = Real.exp (-8) := by rw [← Real.exp_nat_mul]; norm_num
          have hs2 : (Real.exp 4) ^ 2 = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
          have h1 : 2 * (g2 z * r z) ≤ Real.exp (-8) * (g2 z * r z) ^ 2 + Real.exp 8 := by
            nlinarith [sq_nonneg (Real.exp (-4) * (g2 z * r z) - Real.exp 4), hexp1, hs1, hs2]
          have h2 : (g2 z * r z) ^ 2 ≤ ((g2 z) ^ 4 + (r z) ^ 4) / 2 := by
            nlinarith [sq_nonneg ((g2 z) ^ 2 - (r z) ^ 2)]
          nlinarith [Real.exp_pos (-8)]
        dsimp only [U]; rw [Set.indicator_of_mem hz]; linarith
    have hS_meas_val : μ.real S = Real.exp (-16) := by
      have hSeq : S = {z : Fin n → ℂ | 16 < ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2} := by
        ext z; change 16 < r z ↔ 16 < ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2; simp only [r, norm_inner_symm]
      rw [hSeq]; exact measureReal_norm_inner_sq_gt hy (by norm_num)
    have hint_U : ∫ z, U z ∂μ = (125 / 4 : ℝ) * Real.exp (-8) := by
      dsimp only [U]
      rw [integral_const_mul,
        integral_add (f := fun z ↦ (Real.exp (-8) / 4) * ((g2 z) ^ 4 + (r z) ^ 4))
          (g := fun z ↦ (Real.exp 8 / 2) * S.indicator (fun _ ↦ (1 : ℝ)) z)
          ((hi_g4.add hi_r4).const_mul _) (hi_ind.const_mul _),
        integral_const_mul, integral_const_mul, integral_add hi_g4 hi_r4,
        integral_indicator_const _ hS_meas, smul_eq_mul, mul_one, hS_meas_val,
        hg4_eq, hr4_eq, hg4.2, hr4.2]
      have hexp : Real.exp 8 / 2 * Real.exp (-16) = Real.exp (-8) / 2 := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
      norm_num [Nat.factorial]; linarith [hexp]
    exact ((integral_mono hi_E hi_U hpt_E).trans_eq hint_U).trans exp_neg_eight_mul_le
  have hsplit : ∫ z, G z ∂μ = ∫ z, (2 * (t z) ^ 2 - (3 / 8 : ℝ) * |t z| * r z) ∂μ +
      (1 / 2 : ℝ) * ∫ z, g2 z * r z ∂μ - ∫ z, E z ∂μ := by
    rw [show G = fun z ↦ H z - E z from funext fun z ↦ by dsimp only [G, E]; ring,
      integral_sub hi_H hi_E]
    have hH_eq : H = fun z ↦
        (2 * (t z) ^ 2 - (3 / 8 : ℝ) * |t z| * r z) + (1 / 2 : ℝ) * (g2 z * r z) :=
      funext fun z ↦ by dsimp only [H]; ring
    rw [hH_eq, integral_add hi_main (hi_g2r.const_mul _), integral_const_mul]
  rw [hsplit, hint_g2r]; linarith

/-- Uniform Wirtinger flow local curvature lower bound on the neighborhood
`phaseDist x x_s ≤ 1 / 8` for unit signals `x_s ∈ ℂⁿ` (`n ≥ 2`) under `m ≥ C n log n` i.i.d.
standard proper complex Gaussian measurements, with failure probability `O(m⁻²)`. -/
theorem wirtinger_local_curvature_unit :
    ∃ C > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
        ∀ {x_s : EuclideanSpace ℂ (Fin n)}, ‖x_s‖ = 1 →
          1 - C_prob / (m : ℝ) ^ 2 ≤
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ |
                let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
                let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
                ∀ x : EuclideanSpace ℂ (Fin n), phaseDist x x_s ≤ 1 / 8 →
                  ∀ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s →
                    let h := x - Complex.exp ((φ : ℂ) * Complex.I) • x_s
                    (1 / 4 : ℝ) * phaseDist x x_s ^ 2 +
                        (1 / 10 : ℝ) * ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, h⟫_ℂ‖ ^ 4) ≤
                      (⟪h, phaseQuarticGrad v b x⟫_ℂ).re} := by
  obtain ⟨C₁, hC₁, c₁, hc₁, hunif⟩ :=
    uniform_lipschitz_subexp_concentration (R := 1) (B := 160) (L := 250) (ε := 1 / 10)
      zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hspec⟩ :=
    spectralInitMatrix_opNorm_concentration_prob_m (δ := 1 / 10) (by norm_num)
  refine ⟨max C₁ C₂, by positivity, 16 / c₁ ^ 2 + 6, by positivity,
    fun {n m} hn hm hCm {x_s} hxs ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  have hlogn : 0 ≤ Real.log (n : ℝ) := (half_lt_log_of_two_le hn).le.trans' (by norm_num)
  have hC₁m : C₁ * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Nat.cast_nonneg _)) hlogn).trans hCm
  have hC₂m : C₂ * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Nat.cast_nonneg _)) hlogn).trans hCm
  let W := realInnerSubspace x_s
  let G : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ := fun y z ↦
    let w := WithLp.toLp 2 z
    let t := (⟪w, x_s⟫_ℂ * star ⟪w, y⟫_ℂ).re
    let r := ‖⟪w, y⟫_ℂ‖ ^ 2; let g2 := ‖⟪w, x_s⟫_ℂ‖ ^ 2
    phaseCutoff 4 r * (2 * t ^ 2 - (3 / 8 : ℝ) * |t| * r + (1 / 2 : ℝ) * g2 * r)
  have hG_meas : ∀ y ∈ W, ‖y‖ ≤ 1 → AEStronglyMeasurable (G y) μ := fun y _ _ ↦
    Continuous.aestronglyMeasurable (by simp_rw [G, phaseCutoff_def]; fun_prop)
  have hG_bd : ∀ y ∈ W, ‖y‖ ≤ 1 → ∀ z : Fin n → ℂ,
      |G y z| ≤ 160 * (1 + ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) := fun y _ _ z ↦ by
    simpa only [G, norm_inner_symm (WithLp.toLp 2 z) x_s] using
      cutoff_curvature_abs_le (⟪WithLp.toLp 2 z, x_s⟫_ℂ) (⟪WithLp.toLp 2 z, y⟫_ℂ)
  have hG_lip : ∀ y₁ ∈ W, ‖y₁‖ ≤ 1 → ∀ y₂ ∈ W, ‖y₂‖ ≤ 1 → ∀ z : Fin n → ℂ,
      |G y₁ z - G y₂ z| ≤
        250 * (1 + ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) * ‖⟪y₁ - y₂, WithLp.toLp 2 z⟫_ℂ‖ :=
    fun y₁ _ _ y₂ _ _ z ↦ by
      have h := cutoff_curvature_lipschitz (⟪WithLp.toLp 2 z, x_s⟫_ℂ)
        (⟪WithLp.toLp 2 z, y₁⟫_ℂ) (⟪WithLp.toLp 2 z, y₂⟫_ℂ)
      rw [← inner_sub_right, norm_inner_symm (WithLp.toLp 2 z) (y₁ - y₂)] at h
      simpa only [G, norm_inner_symm x_s (WithLp.toLp 2 z)] using h
  let E1 : Set (Fin m → Fin n → ℂ) :=
    {w | ∀ y ∈ W, ‖y‖ ≤ 1 → |(1 / (m : ℝ)) * ∑ k : Fin m, G y (w k) - ∫ z, G y z ∂μ| ≤ 1 / 10}
  let E2 : Set (Fin m → Fin n → ℂ) :=
    {w | ∀ y : EuclideanSpace ℂ (Fin n),
      |(1 / (m : ℝ)) * ∑ k : Fin m,
          ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 (w k), y⟫_ℂ‖ ^ 2 -
        (‖y‖ ^ 2 + ‖⟪x_s, y⟫_ℂ‖ ^ 2)| ≤ (1 / 10 : ℝ) * ‖y‖ ^ 2}
  have hE1_meas : MeasurableSet E1 := by
    dsimp only [E1]; simp only [Set.ofPred_forall]
    exact (isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le (by simp_rw [G, phaseCutoff_def]; fun_prop) continuous_const).measurableSet
  have hE2_meas : MeasurableSet E2 := by
    dsimp only [E2]; simp only [Set.ofPred_forall]
    exact (isClosed_iInter fun y ↦ isClosed_le (by fun_prop) continuous_const).measurableSet
  have hB1 := measureReal_compl_le_of_one_sub_le P hE1_meas
    (hunif hn hm hC₁m W hxs G hG_meas hG_bd hG_lip)
  have hB2 := measureReal_compl_le_of_one_sub_le P hE2_meas (hspec hn hm hC₂m hxs)
  have hexp_bd : 4 * Real.exp (-c₁ * (m : ℝ)) ≤ (16 / c₁ ^ 2) / (m : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (exp_neg_mul_le_div_sq hc₁ (Nat.cast_pos.mpr hm))
      (by norm_num)).trans_eq (by ring)
  have hB_union : P.real (E1ᶜ ∪ E2ᶜ) ≤ (16 / c₁ ^ 2 + 6) / (m : ℝ) ^ 2 := by
    linarith [measureReal_union_le (μ := P) E1ᶜ E2ᶜ,
      show (16 / c₁ ^ 2) / (m : ℝ) ^ 2 + 3 / (m : ℝ) ^ 2 + 3 / (m : ℝ) ^ 2 =
        (16 / c₁ ^ 2 + 6) / (m : ℝ) ^ 2 by ring]
  refine measureReal_univ_sub_le_of_union P (fun w ↦ ?_) hB_union
  by_cases hw : w ∈ E1ᶜ ∪ E2ᶜ
  · exact Or.inr hw
  · left
    have hw1 : w ∈ E1 := by by_contra h; exact hw (Or.inl h)
    have hw2 : w ∈ E2 := by by_contra h; exact hw (Or.inr h)
    intro x hx φ hφ
    let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
    let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
    let h := x - Complex.exp ((φ : ℂ) * Complex.I) • x_s
    let h' := Complex.exp (-(φ : ℂ) * Complex.I) • h
    have hrot := phase_rotate_grad_eq v x_s x φ
    have hh'_norm : ‖h'‖ = phaseDist x x_s := by
      dsimp only [h']; rw [norm_smul, norm_exp_neg_mul_I, one_mul]; exact hφ
    have hh'_im : (⟪x_s, h'⟫_ℂ).im = 0 := phase_aligned_im_eq_zero hφ
    by_cases hh0 : h' = 0
    · have hd0 : phaseDist x x_s = 0 := by rw [← hh'_norm, hh0, norm_zero]
      have hsum0 : ∑ k : Fin m, ‖⟪v k, h⟫_ℂ‖ ^ 4 = 0 := Finset.sum_eq_zero fun k _ ↦ by
        rw [hrot.2.2 k, show Complex.exp (-(φ : ℂ) * Complex.I) • h = h' from rfl, hh0]; simp
      have hquad0 : ∑ k : Fin m, wirtingerQuadTerm (v k) x_s h' = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hh0, wirtingerQuadTerm_def]; simp
      change (1 / 4 : ℝ) * phaseDist x x_s ^ 2 +
        (1 / 10 : ℝ) * ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, h⟫_ℂ‖ ^ 4) ≤
        (⟪h, phaseQuarticGrad v b x⟫_ℂ).re
      rw [hrot.1, hquad0, hsum0, hd0]; simp
    · set d : ℝ := ‖h'‖; have hd_pos : 0 < d := norm_pos_iff.mpr hh0
      let y : EuclideanSpace ℂ (Fin n) := (d⁻¹ : ℝ) • h'
      have hy_norm : ‖y‖ = 1 := by
        dsimp only [y]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
      have hy_W : y ∈ W := W.smul_mem (d⁻¹ : ℝ) hh'_im
      have hh'_eq : h' = d • y := by
        dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      have hterm_scale (k : Fin m) :
          wirtingerQuadTerm (v k) x_s h' - (1 / 10 : ℝ) * ‖⟪v k, h⟫_ℂ‖ ^ 4 =
            d ^ 2 * (2 * ((⟪v k, x_s⟫_ℂ * star ⟪v k, y⟫_ℂ).re) ^ 2 +
              3 * d * (⟪v k, x_s⟫_ℂ * star ⟪v k, y⟫_ℂ).re * ‖⟪v k, y⟫_ℂ‖ ^ 2 +
              (9 / 10 : ℝ) * d ^ 2 * (‖⟪v k, y⟫_ℂ‖ ^ 2) ^ 2) := by
        rw [hrot.2.2 k, show Complex.exp (-(φ : ℂ) * Complex.I) • h = h' from rfl,
          wirtingerQuadTerm_def, hh'_eq, real_smul_euclidean d y, inner_smul_right,
          star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
          show ⟪v k, x_s⟫_ℂ * (star ⟪v k, y⟫_ℂ * (d : ℂ)) =
            (d : ℂ) * (⟪v k, x_s⟫_ℂ * star ⟪v k, y⟫_ℂ) by ring,
          Complex.re_ofReal_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]; ring
      have hpt_lb (k : Fin m) :
          G y (w k) - (1 / 2 : ℝ) * (‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, y⟫_ℂ‖ ^ 2) ≤
            2 * ((⟪v k, x_s⟫_ℂ * star ⟪v k, y⟫_ℂ).re) ^ 2 +
              3 * d * (⟪v k, x_s⟫_ℂ * star ⟪v k, y⟫_ℂ).re * ‖⟪v k, y⟫_ℂ‖ ^ 2 +
              (9 / 10 : ℝ) * d ^ 2 * (‖⟪v k, y⟫_ℂ‖ ^ 2) ^ 2 := by
        have ht2 : ((⟪v k, x_s⟫_ℂ * star ⟪v k, y⟫_ℂ).re) ^ 2 ≤
            ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, y⟫_ℂ‖ ^ 2 := by
          have h1 : |(⟪v k, x_s⟫_ℂ * star ⟪v k, y⟫_ℂ).re| ≤ ‖⟪v k, x_s⟫_ℂ‖ * ‖⟪v k, y⟫_ℂ‖ :=
            (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
          simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa only [G, v, mul_assoc] using pointwise_wirtinger_cutoff_lower_bound hd_pos.le
          (hh'_norm.trans_le hx) (sq_nonneg _) ht2 (phaseCutoff_nonneg 4 _) (phaseCutoff_le_one 4 _)
      have hG_avg : ∫ z, G y z ∂μ - 1 / 10 ≤ (1 / (m : ℝ)) * ∑ k : Fin m, G y (w k) := by
        linarith [(abs_le.mp (hw1 y hy_W hy_norm.le)).1]
      have hspec_avg : (1 / (m : ℝ)) * ∑ k : Fin m,
          ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, y⟫_ℂ‖ ^ 2 ≤ 1 + ‖⟪x_s, y⟫_ℂ‖ ^ 2 + 1 / 10 := by
        have h1 := (abs_le.mp (hw2 y)).2; rw [hy_norm, one_pow, mul_one] at h1; linarith
      have hexp_lb := integral_cutoff_curvature_lower_bound hxs hy_norm hy_W
      have havg_lb : (1 / 4 : ℝ) ≤ (1 / (m : ℝ)) * ∑ k : Fin m,
          (2 * ((⟪v k, x_s⟫_ℂ * star ⟪v k, y⟫_ℂ).re) ^ 2 +
            3 * d * (⟪v k, x_s⟫_ℂ * star ⟪v k, y⟫_ℂ).re * ‖⟪v k, y⟫_ℂ‖ ^ 2 +
            (9 / 10 : ℝ) * d ^ 2 * (‖⟪v k, y⟫_ℂ‖ ^ 2) ^ 2) := by
        have hsum_le := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun k _ ↦ hpt_lb k)
          (by positivity : 0 ≤ 1 / (m : ℝ))
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le; linarith
      have hdiff_eq : (⟪h, phaseQuarticGrad v b x⟫_ℂ).re -
          (1 / 10 : ℝ) * ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, h⟫_ℂ‖ ^ 4) =
          d ^ 2 * ((1 / (m : ℝ)) * ∑ k : Fin m,
            (2 * ((⟪v k, x_s⟫_ℂ * star ⟪v k, y⟫_ℂ).re) ^ 2 +
              3 * d * (⟪v k, x_s⟫_ℂ * star ⟪v k, y⟫_ℂ).re * ‖⟪v k, y⟫_ℂ‖ ^ 2 +
              (9 / 10 : ℝ) * d ^ 2 * (‖⟪v k, y⟫_ℂ‖ ^ 2) ^ 2)) := by
        rw [hrot.1, show (1 / (m : ℝ)) * ∑ k : Fin m, wirtingerQuadTerm (v k) x_s h' -
            (1 / 10 : ℝ) * ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, h⟫_ℂ‖ ^ 4) =
            (1 / (m : ℝ)) * ∑ k : Fin m,
              (wirtingerQuadTerm (v k) x_s h' - (1 / 10 : ℝ) * ‖⟪v k, h⟫_ℂ‖ ^ 4) by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring]
        simp_rw [hterm_scale, ← Finset.mul_sum]; ring
      have hmul := mul_le_mul_of_nonneg_left havg_lb (sq_nonneg d)
      rw [← hdiff_eq, hh'_norm] at hmul; linarith

end LocalCurvature

/-! ### 3. Deterministic Moderate-`m` Local Smoothness -/

section ModerateSmoothness

/-- Deterministic upper bound on the squared Wirtinger gradient norm `‖∇f(x)‖²` in the
neighborhood `phaseDist x x_s ≤ 1 / 8` under sample-covariance, spectral, and maximum-norm
controls. -/
theorem wirtinger_local_smoothness_moderate_m {n m : ℕ} (hm : 1 ≤ m)
    {v : Fin m → EuclideanSpace ℂ (Fin n)} {x_s : EuclideanSpace ℂ (Fin n)} (_hxs : ‖x_s‖ = 1)
    (hcov : ∀ w : EuclideanSpace ℂ (Fin n),
      (1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, w⟫_ℂ‖ ^ 2 ≤ 2 * ‖w‖ ^ 2)
    (hspec : ∀ h : EuclideanSpace ℂ (Fin n),
      (1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, h⟫_ℂ‖ ^ 2 ≤ 3 * ‖h‖ ^ 2)
    (hmax_g : ∀ k : Fin m, ‖⟪v k, x_s⟫_ℂ‖ ^ 2 ≤ (n : ℝ))
    (hmax_v : ∀ k : Fin m, ‖v k‖ ^ 2 ≤ 16 * (n : ℝ))
    {x : EuclideanSpace ℂ (Fin n)} (hx : phaseDist x x_s ≤ 1 / 8)
    {φ : ℝ} (hφ : ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s) :
    let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
    let h := x - Complex.exp ((φ : ℂ) * Complex.I) • x_s
    ‖phaseQuarticGrad v b x‖ ^ 2 ≤
      96 * (n : ℝ) * phaseDist x x_s ^ 2 +
        42 * (n : ℝ) * ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, h⟫_ℂ‖ ^ 4) := by
  intro b h
  let u_s := Complex.exp ((φ : ℂ) * Complex.I) • x_s
  let g := phaseQuarticGrad v b x
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hgg : ‖g‖ ^ 2 ≤ (1 / (m : ℝ)) * ∑ k : Fin m,
      |‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2| * ‖⟪v k, x⟫_ℂ‖ * ‖⟪v k, g⟫_ℂ‖ := by
    have h1 : ‖g‖ ^ 2 = ‖⟪g, g⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
    have h2 : ⟪g, phaseQuarticGrad v b x⟫_ℂ = ((1 / (m : ℝ) : ℝ) : ℂ) * ∑ k : Fin m,
        (((‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2 : ℝ) : ℂ) * ⟪v k, x⟫_ℂ) * ⟪g, v k⟫_ℂ := by
      rw [phaseQuarticGrad_def, real_smul_euclidean, inner_smul_right, inner_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_smul_euclidean, inner_smul_right, inner_smul_right]; ring
    rw [h1, show ⟪g, g⟫_ℂ = ⟪g, phaseQuarticGrad v b x⟫_ℂ from rfl, h2, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
      (by positivity)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inner_symm g (v k)]
  have hcs : ‖g‖ ^ 4 ≤ (2 * ‖g‖ ^ 2) *
      ((1 / (m : ℝ)) * ∑ k : Fin m, (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (sq_nonneg _) hgg 2
    have hsum_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun k ↦ |‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2| * ‖⟪v k, x⟫_ℂ‖) (fun k ↦ ‖⟪v k, g⟫_ℂ‖)
    have hsum_eq : ∑ k : Fin m, (|‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2| * ‖⟪v k, x⟫_ℂ‖) ^ 2 =
        ∑ k : Fin m, (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, sq_abs]
    rw [hsum_eq] at hsum_cs
    have h1 := mul_le_mul_of_nonneg_left hsum_cs (sq_nonneg (1 / (m : ℝ)))
    have hnn_rhs : 0 ≤ (1 / (m : ℝ)) * ∑ k : Fin m,
        (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity)
    have h2 := mul_le_mul_of_nonneg_right (hcov g) hnn_rhs
    have heq1 : ((1 / (m : ℝ)) * ∑ k : Fin m,
        |‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2| * ‖⟪v k, x⟫_ℂ‖ * ‖⟪v k, g⟫_ℂ‖) ^ 2 =
        (1 / (m : ℝ)) ^ 2 * (∑ k : Fin m,
          (|‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2| * ‖⟪v k, x⟫_ℂ‖) * ‖⟪v k, g⟫_ℂ‖) ^ 2 := by ring
    have heq2 : (1 / (m : ℝ)) ^ 2 * ((∑ k : Fin m,
        (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2) * ∑ k : Fin m, ‖⟪v k, g⟫_ℂ‖ ^ 2) =
        ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, g⟫_ℂ‖ ^ 2) * ((1 / (m : ℝ)) * ∑ k : Fin m,
          (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2) := by ring
    linarith [show ‖g‖ ^ 4 = (‖g‖ ^ 2) ^ 2 by ring]
  have hg2_le : ‖g‖ ^ 2 ≤ 2 * ((1 / (m : ℝ)) * ∑ k : Fin m,
      (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2) := by
    by_cases hg0 : ‖g‖ = 0
    · rw [hg0, zero_pow (by norm_num)]
      exact mul_nonneg zero_le_two
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity))
    · have : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)); nlinarith
  have hterm (k : Fin m) :
      (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2 ≤
        16 * (n : ℝ) * (‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, h⟫_ℂ‖ ^ 2) +
          21 * (n : ℝ) * ‖⟪v k, h⟫_ℂ‖ ^ 4 := by
    set z := ⟪v k, u_s⟫_ℂ; set w := ⟪v k, h⟫_ℂ
    set a := (star z * w).re; set g2 := ‖⟪v k, x_s⟫_ℂ‖ ^ 2; set c := ‖w‖ ^ 2
    have hz2 : ‖z‖ ^ 2 = g2 := by
      dsimp only [z, u_s, g2]
      rw [inner_smul_right, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hnorm_x : ‖⟪v k, x⟫_ℂ‖ ^ 2 = g2 + 2 * a + c := by
      rw [show ⟪v k, x⟫_ℂ = z + w by
        rw [show x = u_s + h by dsimp only [h, u_s]; abel, inner_add_right], ← hz2]
      simp only [a, c, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hdiff : ‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2 = 2 * a + c := by
      rw [hnorm_x]; dsimp only [b, g2]; ring
    have ha1 : |a| ≤ ‖z‖ * ‖w‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    have ha2 : a ^ 2 ≤ g2 * c := by
      simpa only [sq_abs, mul_pow, hz2, c] using pow_le_pow_left₀ (abs_nonneg a) ha1 2
    have hx_ub : ‖⟪v k, x⟫_ℂ‖ ^ 2 ≤ 2 * g2 + 2 * c := by
      rw [hnorm_x]; nlinarith [le_abs_self a, ha1, sq_nonneg (‖z‖ - ‖w‖), hz2]
    have hc_le : c ≤ (n : ℝ) / 4 := by
      have hcs_sq : c ≤ ‖v k‖ ^ 2 * ‖h‖ ^ 2 := by
        simpa only [mul_pow, c] using
          pow_le_pow_left₀ (norm_nonneg w) (norm_inner_le_norm (v k) h) 2
      have hh_sq : ‖h‖ ^ 2 ≤ 1 / 64 := by nlinarith [hφ.trans_le hx, norm_nonneg h]
      nlinarith [hmax_v k, sq_nonneg ‖v k‖, sq_nonneg ‖h‖]
    have hstep1 : (2 * a + c) ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2 ≤
        16 * a ^ 2 * g2 + 16 * a ^ 2 * c + 4 * c ^ 2 * g2 + 4 * c ^ 3 := by
      linarith [mul_le_mul (by nlinarith [sq_nonneg (2 * a - c)] :
        (2 * a + c) ^ 2 ≤ 8 * a ^ 2 + 2 * c ^ 2) hx_ub (sq_nonneg _) (by positivity)]
    have hg_le : g2 ≤ (n : ℝ) := hmax_g k
    have hg2_nn : 0 ≤ g2 := sq_nonneg _; have hc_nn : 0 ≤ c := sq_nonneg _
    have h16ag : 16 * a ^ 2 * g2 ≤ 16 * (n : ℝ) * (g2 * c) := by
      have : 16 * a ^ 2 * g2 ≤ 16 * (g2 * c) * g2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hg_le (show 0 ≤ 16 * (g2 * c) by positivity)]
    have h16ac : 16 * a ^ 2 * c ≤ 16 * (n : ℝ) * c ^ 2 := by
      have : 16 * a ^ 2 * c ≤ 16 * (g2 * c) * c := by nlinarith
      linarith [mul_le_mul_of_nonneg_right (show 16 * g2 ≤ 16 * (n : ℝ) by linarith) (sq_nonneg c)]
    rw [hdiff, show ‖⟪v k, h⟫_ℂ‖ ^ 4 = c ^ 2 by dsimp only [c, w]; ring]; nlinarith [sq_nonneg c]
  have hsum_ub : (1 / (m : ℝ)) * ∑ k : Fin m,
      (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2 ≤
      16 * (n : ℝ) * ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, h⟫_ℂ‖ ^ 2) +
        21 * (n : ℝ) * ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, h⟫_ℂ‖ ^ 4) := by
    have h1 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun k _ ↦ hterm k)
      (by positivity : 0 ≤ 1 / (m : ℝ))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1; linarith
  have hspec_h := hspec h; rw [hφ] at hspec_h
  linarith [mul_le_mul_of_nonneg_left hspec_h (show 0 ≤ 32 * (n : ℝ) by positivity)]

end ModerateSmoothness

/-! ### 4. Large-`m` Coordinate Fourth-Tensor Local Regularity -/

section LargeMRegularity

private lemma single_inner_basis {n : ℕ} (i : Fin n) (z : Fin n → ℂ) :
    ⟪EuclideanSpace.single i (1 : ℂ), WithLp.toLp 2 z⟫_ℂ = z i := by
  simp [PiLp.inner_apply, PiLp.single_apply]

private lemma norm_single_basis {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by simp

private lemma four_coord_sq_integrable_and_le {n : ℕ} (i j l p : Fin n) :
    let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
    let T : (Fin n → ℂ) → ℂ := fun z ↦ z i * star (z j) * z l * star (z p)
    Integrable (fun z ↦ ‖T z‖ ^ 2) μ ∧ ∫ z, ‖T z‖ ^ 2 ∂μ ≤ 24 := by
  intro μ T
  have hi4 (q : Fin n) : Integrable (fun z : Fin n → ℂ ↦ (‖z q‖ ^ 2) ^ 4) μ ∧
      ∫ z : Fin n → ℂ, (‖z q‖ ^ 2) ^ 4 ∂μ = 24 := by
    have h := norm_inner_even_pow_gaussian (norm_single_basis q) 4
    simp_rw [single_inner_basis] at h
    exact ⟨h.1, by rw [h.2]; norm_num [Nat.factorial]⟩
  let D : (Fin n → ℂ) → ℝ := fun z ↦
    (1 / 4 : ℝ) * ((‖z i‖ ^ 2) ^ 4 + (‖z j‖ ^ 2) ^ 4 + (‖z l‖ ^ 2) ^ 4 + (‖z p‖ ^ 2) ^ 4)
  have hi_ij : Integrable (fun z : Fin n → ℂ ↦ (‖z i‖ ^ 2) ^ 4 + (‖z j‖ ^ 2) ^ 4) μ :=
    (hi4 i).1.add (hi4 j).1
  have hi_ijl : Integrable (fun z : Fin n → ℂ ↦
      ((‖z i‖ ^ 2) ^ 4 + (‖z j‖ ^ 2) ^ 4) + (‖z l‖ ^ 2) ^ 4) μ := hi_ij.add (hi4 l).1
  have hiD : Integrable D μ := (hi_ijl.add (hi4 p).1).const_mul _
  have hpt (z : Fin n → ℂ) : ‖T z‖ ^ 2 ≤ D z := by
    have hnorm : ‖T z‖ ^ 2 = ‖z i‖ ^ 2 * ‖z j‖ ^ 2 * ‖z l‖ ^ 2 * ‖z p‖ ^ 2 := by
      dsimp only [T]; simp only [norm_mul, norm_star, mul_pow]
    rw [hnorm]; dsimp only [D]
    set a := ‖z i‖ ^ 2; set b := ‖z j‖ ^ 2; set c := ‖z l‖ ^ 2; set d := ‖z p‖ ^ 2
    nlinarith [sq_nonneg (a * b - c * d), sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2)]
  have hiT : Integrable (fun z ↦ ‖T z‖ ^ 2) μ :=
    Integrable.mono' hiD (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt z)
  have hintD : ∫ z, D z ∂μ = 24 := by
    dsimp only [D]
    rw [integral_const_mul, integral_add hi_ijl (hi4 p).1, integral_add hi_ij (hi4 l).1,
      integral_add (hi4 i).1 (hi4 j).1, (hi4 i).2, (hi4 j).2, (hi4 l).2, (hi4 p).2]; norm_num
  exact ⟨hiT, (integral_mono hiT hiD hpt).trans_eq hintD⟩

private lemma sum_mul_four {R : Type*} [CommSemiring R] {n : ℕ} (f g h q : Fin n → R) :
    (∑ i : Fin n, f i) * (∑ j : Fin n, g j) * (∑ l : Fin n, h l) * (∑ p : Fin n, q p) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n, f i * g j * h l * q p := by
  have h2 (u v : Fin n → R) : (∑ i : Fin n, u i) * (∑ j : Fin n, v j) =
      ∑ i : Fin n, ∑ j : Fin n, u i * v j := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
  rw [h2, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring

private lemma four_vector_avg_approx {n m : ℕ} {w : Fin m → Fin n → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hcoord : ∀ i j l p : Fin n,
      ‖((1 / (m : ℝ) : ℝ) : ℂ) * (∑ k : Fin m, w k i * star (w k j) * w k l * star (w k p)) -
        (⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ *
          ⟪EuclideanSpace.single l (1 : ℂ), EuclideanSpace.single p (1 : ℂ)⟫_ℂ +
          ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single p (1 : ℂ)⟫_ℂ *
          ⟪EuclideanSpace.single l (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ)‖ ≤ ε)
    (a b c d : EuclideanSpace ℂ (Fin n)) :
    let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
    ‖((1 / (m : ℝ) : ℝ) : ℂ) * (∑ k : Fin m,
        ⟪a, v k⟫_ℂ * star ⟪b, v k⟫_ℂ * ⟪c, v k⟫_ℂ * star ⟪d, v k⟫_ℂ) -
      (⟪a, b⟫_ℂ * ⟪c, d⟫_ℂ + ⟪a, d⟫_ℂ * ⟪c, b⟫_ℂ)‖ ≤
      (n : ℝ) ^ 2 * ε * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  intro v
  let e (i : Fin n) : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i (1 : ℂ)
  let M (i j l p : Fin n) : ℂ := ⟪e i, e j⟫_ℂ * ⟪e l, e p⟫_ℂ + ⟪e i, e p⟫_ℂ * ⟪e l, e j⟫_ℂ
  let A (i j l p : Fin n) : ℂ :=
    ((1 / (m : ℝ) : ℝ) : ℂ) * ∑ k : Fin m, w k i * star (w k j) * w k l * star (w k p)
  have hQ_exp : ((1 / (m : ℝ) : ℝ) : ℂ) * (∑ k : Fin m,
      ⟪a, v k⟫_ℂ * star ⟪b, v k⟫_ℂ * ⟪c, v k⟫_ℂ * star ⟪d, v k⟫_ℂ) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
        star (a i) * b j * star (c l) * d p * A i j l p := by
    have hinner_v (u : EuclideanSpace ℂ (Fin n)) (k : Fin m) :
        ⟪u, v k⟫_ℂ = ∑ i : Fin n, star (u i) * w k i := by simp [v, PiLp.inner_apply, mul_comm]
    have hstar_v (u : EuclideanSpace ℂ (Fin n)) (k : Fin m) :
        star ⟪u, v k⟫_ℂ = ∑ j : Fin n, u j * star (w k j) := by
      rw [hinner_v, star_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul, star_star, mul_comm]
    have hterm (k : Fin m) : ⟪a, v k⟫_ℂ * star ⟪b, v k⟫_ℂ * ⟪c, v k⟫_ℂ * star ⟪d, v k⟫_ℂ =
        ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          star (a i) * b j * star (c l) * d p * (w k i * star (w k j) * w k l * star (w k p)) := by
      rw [hinner_v a k, hstar_v b k, hinner_v c k, hstar_v d k, sum_mul_four]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    simp_rw [hterm, A, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hE_exp : ⟪a, b⟫_ℂ * ⟪c, d⟫_ℂ + ⟪a, d⟫_ℂ * ⟪c, b⟫_ℂ =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
        star (a i) * b j * star (c l) * d p * M i j l p := by
    have hdelta (i j : Fin n) : ⟪e i, e j⟫_ℂ = if i = j then (1 : ℂ) else 0 := by
      dsimp only [e]; rw [PiLp.inner_apply]; simp [PiLp.single_apply, eq_comm]
    have hinner_ab (u y : EuclideanSpace ℂ (Fin n)) : ⟪u, y⟫_ℂ = ∑ i : Fin n, star (u i) * y i := by
      simp [PiLp.inner_apply, mul_comm]
    have hpair (u₁ u₂ u₃ u₄ : EuclideanSpace ℂ (Fin n)) :
        ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
          star (u₁ i) * u₂ j * star (u₃ l) * u₄ p * (⟪e i, e j⟫_ℂ * ⟪e l, e p⟫_ℂ) =
          ⟪u₁, u₂⟫_ℂ * ⟪u₃, u₄⟫_ℂ := by
      simp_rw [hdelta]
      have hp (i j l : Fin n) : ∑ p : Fin n, star (u₁ i) * u₂ j * star (u₃ l) * u₄ p *
          ((if i = j then (1 : ℂ) else 0) * (if l = p then (1 : ℂ) else 0)) =
          star (u₁ i) * u₂ j * star (u₃ l) * u₄ l * (if i = j then (1 : ℂ) else 0) := by
        simp [mul_ite, mul_zero, mul_one]
      simp_rw [hp]
      have hj (i : Fin n) : ∑ j : Fin n, ∑ l : Fin n,
          star (u₁ i) * u₂ j * star (u₃ l) * u₄ l * (if i = j then (1 : ℂ) else 0) =
          ∑ l : Fin n, star (u₁ i) * u₂ i * star (u₃ l) * u₄ l := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [mul_ite, mul_zero, mul_one]
      simp_rw [hj, hinner_ab u₁ u₂, hinner_ab u₃ u₄, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have h2 : ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
        star (a i) * b j * star (c l) * d p * (⟪e i, e p⟫_ℂ * ⟪e l, e j⟫_ℂ) =
        ⟪a, d⟫_ℂ * ⟪c, b⟫_ℂ := by
      rw [← hpair a d c b]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      trans ∑ l : Fin n, ∑ p : Fin n, ∑ j : Fin n,
          star (a i) * b j * star (c l) * d p * (⟪e i, e p⟫_ℂ * ⟪e l, e j⟫_ℂ)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [M]; simp_rw [mul_add, Finset.sum_add_distrib]; rw [hpair a b c d, h2]
  have hdiff : ((1 / (m : ℝ) : ℝ) : ℂ) * (∑ k : Fin m,
      ⟪a, v k⟫_ℂ * star ⟪b, v k⟫_ℂ * ⟪c, v k⟫_ℂ * star ⟪d, v k⟫_ℂ) -
      (⟪a, b⟫_ℂ * ⟪c, d⟫_ℂ + ⟪a, d⟫_ℂ * ⟪c, b⟫_ℂ) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
        star (a i) * b j * star (c l) * d p * (A i j l p - M i j l p) := by
    rw [hQ_exp, hE_exp]; simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  have hl1 (u : EuclideanSpace ℂ (Fin n)) : ∑ i : Fin n, ‖u i‖ ≤ Real.sqrt (n : ℝ) * ‖u‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖u i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    rw [← EuclideanSpace.norm_sq_eq] at hcs
    have hsq : (∑ i : Fin n, ‖u i‖) ^ 2 ≤ (Real.sqrt (n : ℝ) * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; exact hcs
    have hnn : 0 ≤ ∑ i : Fin n, ‖u i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (u i)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (norm_nonneg u)]
  have hnorm_le : ‖∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
      star (a i) * b j * star (c l) * d p * (A i j l p - M i j l p)‖ ≤
      (∑ i : Fin n, ‖a i‖) * (∑ j : Fin n, ‖b j‖) * (∑ l : Fin n, ‖c l‖) *
        (∑ p : Fin n, ‖d p‖) * ε := by
    calc ‖∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
            star (a i) * b j * star (c l) * d p * (A i j l p - M i j l p)‖
        ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
            ‖star (a i) * b j * star (c l) * d p * (A i j l p - M i j l p)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ norm_sum_le _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ p : Fin n,
            ‖a i‖ * ‖b j‖ * ‖c l‖ * ‖d p‖ * ε := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun p _ ↦ ?_
          simp only [norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_left (hcoord i j l p) (by positivity)
      _ = (∑ i : Fin n, ‖a i‖) * (∑ j : Fin n, ‖b j‖) * (∑ l : Fin n, ‖c l‖) *
            (∑ p : Fin n, ‖d p‖) * ε := by
          symm; rw [sum_mul_four]; simp_rw [Finset.sum_mul]
  rw [hdiff]
  refine hnorm_le.trans ?_
  have h1 := mul_le_mul (hl1 a) (hl1 b) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  have h2 := mul_le_mul h1 (hl1 c) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  have h3 := mul_le_mul h2 (hl1 d) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  have hrn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  exact (mul_le_mul_of_nonneg_right h3 hε).trans_eq (by
    calc Real.sqrt (n : ℝ) * ‖a‖ * (Real.sqrt (n : ℝ) * ‖b‖) *
          (Real.sqrt (n : ℝ) * ‖c‖) * (Real.sqrt (n : ℝ) * ‖d‖) * ε
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
            ε * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by ring
      _ = (n : ℝ) ^ 2 * ε * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by rw [hrn]; ring)

private lemma wirtinger_large_m_deterministic {n m : ℕ} (hn : 1 ≤ n)
    {v : Fin m → EuclideanSpace ℂ (Fin n)} {x_s : EuclideanSpace ℂ (Fin n)} (hxs : ‖x_s‖ = 1)
    (hQE : ∀ a b c d : EuclideanSpace ℂ (Fin n),
      ‖((1 / (m : ℝ) : ℝ) : ℂ) * (∑ k : Fin m,
          ⟪a, v k⟫_ℂ * star ⟪b, v k⟫_ℂ * ⟪c, v k⟫_ℂ * star ⟪d, v k⟫_ℂ) -
        (⟪a, b⟫_ℂ * ⟪c, d⟫_ℂ + ⟪a, d⟫_ℂ * ⟪c, b⟫_ℂ)‖ ≤
        (1 / 200 : ℝ) * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖)
    {x : EuclideanSpace ℂ (Fin n)} (hx : phaseDist x x_s ≤ 1 / 8)
    {φ : ℝ} (hφ : ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s) :
    let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
    (1 / 8 : ℝ) * phaseDist x x_s ^ 2 +
        (1 / (1000 * (n : ℝ))) * ‖phaseQuarticGrad v b x‖ ^ 2 ≤
      (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • x_s, phaseQuarticGrad v b x⟫_ℂ).re := by
  intro b
  let Q (a b₁ c d : EuclideanSpace ℂ (Fin n)) : ℂ :=
    ((1 / (m : ℝ) : ℝ) : ℂ) * ∑ k : Fin m,
      ⟪a, v k⟫_ℂ * star ⟪b₁, v k⟫_ℂ * ⟪c, v k⟫_ℂ * star ⟪d, v k⟫_ℂ
  let E (a b₁ c d : EuclideanSpace ℂ (Fin n)) : ℂ :=
    ⟪a, b₁⟫_ℂ * ⟪c, d⟫_ℂ + ⟪a, d⟫_ℂ * ⟪c, b₁⟫_ℂ
  have hQ_norm (a b₁ c d : EuclideanSpace ℂ (Fin n)) :
      ‖Q a b₁ c d‖ ≤ 3 * ‖a‖ * ‖b₁‖ * ‖c‖ * ‖d‖ := by
    have hE_norm : ‖E a b₁ c d‖ ≤ 2 * ‖a‖ * ‖b₁‖ * ‖c‖ * ‖d‖ := by
      have h1 := norm_add_le (⟪a, b₁⟫_ℂ * ⟪c, d⟫_ℂ) (⟪a, d⟫_ℂ * ⟪c, b₁⟫_ℂ)
      rw [norm_mul, norm_mul] at h1
      have h2 := mul_le_mul (norm_inner_le_norm (𝕜 := ℂ) a b₁) (norm_inner_le_norm (𝕜 := ℂ) c d)
        (norm_nonneg _) (by positivity)
      have h3 := mul_le_mul (norm_inner_le_norm (𝕜 := ℂ) a d) (norm_inner_le_norm (𝕜 := ℂ) c b₁)
        (norm_nonneg _) (by positivity)
      dsimp only [E]; linarith
    have htri : ‖Q a b₁ c d‖ ≤ ‖Q a b₁ c d - E a b₁ c d‖ + ‖E a b₁ c d‖ := by
      simpa only [sub_add_cancel] using norm_add_le (Q a b₁ c d - E a b₁ c d) (E a b₁ c d)
    have hnn : 0 ≤ ‖a‖ * ‖b₁‖ * ‖c‖ * ‖d‖ := by positivity
    linarith [hQE a b₁ c d]
  let h := x - Complex.exp ((φ : ℂ) * Complex.I) • x_s
  let h' := Complex.exp (-(φ : ℂ) * Complex.I) • h
  have hrot := phase_rotate_grad_eq v x_s x φ
  have hh'_norm : ‖h'‖ = phaseDist x x_s := by
    dsimp only [h']; rw [norm_smul, norm_exp_neg_mul_I, one_mul]; exact hφ
  have hh'_le : ‖h'‖ ≤ 1 / 8 := hh'_norm.trans_le hx
  have hh'_im : (⟪x_s, h'⟫_ℂ).im = 0 := phase_aligned_im_eq_zero hφ
  have hquad_eq : (1 / (m : ℝ)) * ∑ k : Fin m, wirtingerQuadTerm (v k) x_s h' =
      (Q h' x_s h' x_s + Q x_s x_s h' h' + (3 : ℂ) * Q h' x_s h' h' + Q h' h' h' h').re := by
    have hpt (k : Fin m) : wirtingerQuadTerm (v k) x_s h' =
        (⟪h', v k⟫_ℂ * star ⟪x_s, v k⟫_ℂ * ⟪h', v k⟫_ℂ * star ⟪x_s, v k⟫_ℂ +
          ⟪x_s, v k⟫_ℂ * star ⟪x_s, v k⟫_ℂ * ⟪h', v k⟫_ℂ * star ⟪h', v k⟫_ℂ +
          3 * (⟪h', v k⟫_ℂ * star ⟪x_s, v k⟫_ℂ * ⟪h', v k⟫_ℂ * star ⟪h', v k⟫_ℂ) +
          ⟪h', v k⟫_ℂ * star ⟪h', v k⟫_ℂ * ⟪h', v k⟫_ℂ * star ⟪h', v k⟫_ℂ).re := by
      rw [wirtingerQuadTerm_def]
      have ha : ⟪v k, x_s⟫_ℂ = star ⟪x_s, v k⟫_ℂ := by rw [Complex.star_def, inner_conj_symm]
      have hb : star ⟪v k, h'⟫_ℂ = ⟪h', v k⟫_ℂ := by rw [Complex.star_def, inner_conj_symm]
      have hc : ‖⟪v k, h'⟫_ℂ‖ ^ 2 = ‖⟪h', v k⟫_ℂ‖ ^ 2 := by rw [norm_inner_symm]
      rw [ha, hb, show ‖⟪v k, h'⟫_ℂ‖ ^ 4 = (‖⟪v k, h'⟫_ℂ‖ ^ 2) ^ 2 by ring, hc]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
        Complex.im_ofNat]; ring
    simp_rw [hpt, ← Complex.re_sum, ← Complex.re_ofReal_mul]
    congr 1; dsimp only [Q]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hE_quad : (1 / 2 : ℝ) * ‖h'‖ ^ 2 ≤
      (E h' x_s h' x_s + E x_s x_s h' h' + (3 : ℂ) * E h' x_s h' h' + E h' h' h' h').re := by
    dsimp only [E]
    set r : ℝ := (⟪x_s, h'⟫_ℂ).re; set d : ℝ := ‖h'‖
    have hxx : ⟪x_s, x_s⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hxs]; simp
    have hhh : ⟪h', h'⟫_ℂ = ((d ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    have hxh : ⟪x_s, h'⟫_ℂ = (r : ℂ) := by apply Complex.ext <;> simp [r, hh'_im]
    have hhx : ⟪h', x_s⟫_ℂ = (r : ℂ) := by
      rw [← inner_conj_symm h' x_s, hxh, Complex.conj_ofReal]
    rw [hxx, hhh, hhx, hxh]
    have hval : ((r : ℂ) * (r : ℂ) + (r : ℂ) * (r : ℂ) +
        (1 * ((d ^ 2 : ℝ) : ℂ) + (r : ℂ) * (r : ℂ)) +
        3 * ((r : ℂ) * ((d ^ 2 : ℝ) : ℂ) + ((d ^ 2 : ℝ) : ℂ) * (r : ℂ)) +
        (((d ^ 2 : ℝ) : ℂ) * ((d ^ 2 : ℝ) : ℂ) + ((d ^ 2 : ℝ) : ℂ) * ((d ^ 2 : ℝ) : ℂ))).re =
        3 * (r + d ^ 2) ^ 2 + d ^ 2 - d ^ 4 := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im]; ring
    have hd2 : d ^ 2 ≤ 1 / 2 := by nlinarith [hh'_le, norm_nonneg h']
    rw [hval]; nlinarith [sq_nonneg (r + d ^ 2), hd2, sq_nonneg d]
  have hcurv : (47 / 100 : ℝ) * ‖h'‖ ^ 2 ≤ (⟪h, phaseQuarticGrad v b x⟫_ℂ).re := by
    rw [hrot.1, hquad_eq]
    have hQE_re (a b₁ c d : EuclideanSpace ℂ (Fin n)) :
        (E a b₁ c d).re - (1 / 200 : ℝ) * ‖a‖ * ‖b₁‖ * ‖c‖ * ‖d‖ ≤ (Q a b₁ c d).re := by
      have hd := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hQE a b₁ c d))).1
      rw [Complex.sub_re] at hd; linarith
    have h1' := hQE_re h' x_s h' x_s; have h2' := hQE_re x_s x_s h' h'
    have h3' := hQE_re h' x_s h' h'; have h4' := hQE_re h' h' h' h'
    rw [hxs] at h1' h2' h3'
    have hle1 : ‖h'‖ ^ 3 ≤ ‖h'‖ ^ 2 := by nlinarith [hh'_le, norm_nonneg h']
    have hle2 : ‖h'‖ ^ 4 ≤ ‖h'‖ ^ 2 := by
      have : ‖h'‖ ^ 2 ≤ 1 := by nlinarith [hh'_le, norm_nonneg h']
      nlinarith [sq_nonneg ‖h'‖]
    have hre4 (z₁ z₂ z₃ z₄ : ℂ) : (z₁ + z₂ + (3 : ℂ) * z₃ + z₄).re =
        z₁.re + z₂.re + 3 * z₃.re + z₄.re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero]
    rw [hre4]; rw [hre4] at hE_quad
    have hn1 : (1 / 200 : ℝ) * ‖h'‖ * 1 * ‖h'‖ * 1 = (1 / 200 : ℝ) * ‖h'‖ ^ 2 := by ring
    have hn2 : (1 / 200 : ℝ) * 1 * 1 * ‖h'‖ * ‖h'‖ = (1 / 200 : ℝ) * ‖h'‖ ^ 2 := by ring
    have hn3 : (1 / 200 : ℝ) * ‖h'‖ * 1 * ‖h'‖ * ‖h'‖ = (1 / 200 : ℝ) * ‖h'‖ ^ 3 := by ring
    have hn4 : (1 / 200 : ℝ) * ‖h'‖ * ‖h'‖ * ‖h'‖ * ‖h'‖ = (1 / 200 : ℝ) * ‖h'‖ ^ 4 := by ring
    linarith [sq_nonneg ‖h'‖]
  let g' := phaseQuarticGrad v b (x_s + h'); let x' := x_s + h'
  have hx'_norm : ‖x'‖ ≤ 9 / 8 := (norm_add_le x_s h').trans (by rw [hxs]; linarith)
  have hg_id : ⟪g', g'⟫_ℂ = Q g' x' h' x_s + Q g' x' x_s h' + Q g' x' h' h' := by
    have hLHS : ⟪g', phaseQuarticGrad v b x'⟫_ℂ = ((1 / (m : ℝ) : ℝ) : ℂ) * ∑ k : Fin m,
        ⟪g', v k⟫_ℂ * star ⟪x', v k⟫_ℂ *
          (((‖⟪v k, x'⟫_ℂ‖ ^ 2 - ‖⟪v k, x_s⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) := by
      rw [phaseQuarticGrad_def, real_smul_euclidean, inner_smul_right, inner_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_smul_euclidean, inner_smul_right, inner_smul_right,
        Complex.star_def, inner_conj_symm]; dsimp only [b]; ring
    have hdiff_k (k : Fin m) :
        (((‖⟪v k, x'⟫_ℂ‖ ^ 2 - ‖⟪v k, x_s⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) =
          ⟪h', v k⟫_ℂ * star ⟪x_s, v k⟫_ℂ + ⟪x_s, v k⟫_ℂ * star ⟪h', v k⟫_ℂ +
            ⟪h', v k⟫_ℂ * star ⟪h', v k⟫_ℂ := by
      rw [norm_inner_symm (v k) x', norm_inner_symm (v k) x_s,
        show ⟪x', v k⟫_ℂ = ⟪x_s, v k⟫_ℂ + ⟪h', v k⟫_ℂ by dsimp only [x']; rw [inner_add_left]]
      have hns (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [Complex.ofReal_sub, hns, hns, star_add]; ring
    rw [show ⟪g', g'⟫_ℂ = ⟪g', phaseQuarticGrad v b x'⟫_ℂ from rfl, hLHS]
    simp_rw [hdiff_k, mul_add, Finset.sum_add_distrib]; dsimp only [Q]; ring
  have hg'_norm : ‖g'‖ ≤ 8 * ‖h'‖ := by
    have h1 : ‖g'‖ ^ 2 = ‖⟪g', g'⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
    have htri : ‖Q g' x' h' x_s + Q g' x' x_s h' + Q g' x' h' h'‖ ≤
        ‖Q g' x' h' x_s‖ + ‖Q g' x' x_s h'‖ + ‖Q g' x' h' h'‖ := by
      linarith [norm_add_le (Q g' x' h' x_s + Q g' x' x_s h') (Q g' x' h' h'),
        norm_add_le (Q g' x' h' x_s) (Q g' x' x_s h')]
    have hq1 := hQ_norm g' x' h' x_s; have hq2 := hQ_norm g' x' x_s h'
    have hq3 := hQ_norm g' x' h' h'; rw [hxs] at hq1 hq2
    have hcoeff : 3 * ‖x'‖ * (2 + ‖h'‖) ≤ 8 := by nlinarith [norm_nonneg x', norm_nonneg h']
    have hmul := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (norm_nonneg g') (norm_nonneg h'))
    have hg2 : ‖g'‖ * ‖g'‖ ≤ ‖g'‖ * (8 * ‖h'‖) := by
      have : ‖g'‖ ^ 2 ≤ 8 * ‖g'‖ * ‖h'‖ := by rw [h1, hg_id]; linarith
      linarith [show ‖g'‖ * ‖g'‖ = ‖g'‖ ^ 2 by ring,
        show ‖g'‖ * (8 * ‖h'‖) = 8 * ‖g'‖ * ‖h'‖ by ring]
    by_cases hg0 : ‖g'‖ = 0
    · rw [hg0]; positivity
    · exact le_of_mul_le_mul_left hg2 (lt_of_le_of_ne (norm_nonneg g') (Ne.symm hg0))
  have hg_sq : ‖phaseQuarticGrad v b x‖ ^ 2 ≤ 64 * ‖h'‖ ^ 2 := by
    rw [hrot.2.1]; linarith [show (8 * ‖h'‖) ^ 2 = 64 * ‖h'‖ ^ 2 by ring,
      pow_le_pow_left₀ (norm_nonneg g') hg'_norm 2]
  have hcoeff_n : 1 / (1000 * (n : ℝ)) ≤ 1 / 1000 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hterm_g : (1 / (1000 * (n : ℝ))) * ‖phaseQuarticGrad v b x‖ ^ 2 ≤
      (64 / 1000 : ℝ) * ‖h'‖ ^ 2 :=
    (mul_le_mul hcoeff_n hg_sq (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  dsimp only [h] at hcurv; rw [← hh'_norm]; linarith [sq_nonneg ‖h'‖]

/-- Large-sample Wirtinger local regularity (`m ≥ 8 × 10⁶ n¹⁰`, `n ≥ 1`) proved via direct
coordinate fourth-tensor Chebyshev concentration with failure probability at most `1 / n²`. -/
theorem wirtinger_local_regularity_large_m {n m : ℕ} (hn : 1 ≤ n)
    (hm : (8000000 : ℝ) * (n : ℝ) ^ 10 ≤ (m : ℝ))
    {x_s : EuclideanSpace ℂ (Fin n)} (hxs : ‖x_s‖ = 1) :
    1 - 1 / (n : ℝ) ^ 2 ≤
      (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
        {w : Fin m → Fin n → ℂ |
          let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
          let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
          ∀ x : EuclideanSpace ℂ (Fin n), phaseDist x x_s ≤ 1 / 8 →
            ∀ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s →
              (1 / 8 : ℝ) * phaseDist x x_s ^ 2 +
                  (1 / (1000 * (n : ℝ))) * ‖phaseQuarticGrad v b x‖ ^ 2 ≤
                (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • x_s,
                  phaseQuarticGrad v b x⟫_ℂ).re} := by
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 10 := one_le_pow₀ (by exact_mod_cast hn); linarith
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h ↦ by subst h; simp at hm_pos
  let ε : ℝ := 1 / (400 * (n : ℝ) ^ 2)
  have hε : 0 < ε := by positivity
  let idx := Fin n × Fin n × Fin n × Fin n
  let T (q : idx) (z : Fin n → ℂ) : ℂ :=
    z q.1 * star (z q.2.1) * z q.2.2.1 * star (z q.2.2.2)
  let M (q : idx) : ℂ :=
    ⟪EuclideanSpace.single q.1 (1 : ℂ), EuclideanSpace.single q.2.1 (1 : ℂ)⟫_ℂ *
      ⟪EuclideanSpace.single q.2.2.1 (1 : ℂ), EuclideanSpace.single q.2.2.2 (1 : ℂ)⟫_ℂ +
    ⟪EuclideanSpace.single q.1 (1 : ℂ), EuclideanSpace.single q.2.2.2 (1 : ℂ)⟫_ℂ *
      ⟪EuclideanSpace.single q.2.2.1 (1 : ℂ), EuclideanSpace.single q.2.1 (1 : ℂ)⟫_ℂ
  let Bre (q : idx) : Set (Fin m → Fin n → ℂ) :=
    {w | ε ≤ |(1 / (m : ℝ)) * (∑ k : Fin m, (T q (w k)).re) - (M q).re|}
  let Bim (q : idx) : Set (Fin m → Fin n → ℂ) :=
    {w | ε ≤ |(1 / (m : ℝ)) * (∑ k : Fin m, (T q (w k)).im) - (M q).im|}
  have hT_int (q : idx) : Integrable (T q) μ ∧ ∫ z, T q z ∂μ = M q := by
    have h := four_inner_properComplexGaussianMeasure
      (EuclideanSpace.single q.1 (1 : ℂ)) (EuclideanSpace.single q.2.1 (1 : ℂ))
      (EuclideanSpace.single q.2.2.1 (1 : ℂ)) (EuclideanSpace.single q.2.2.2 (1 : ℂ))
    simp_rw [single_inner_basis] at h; exact h
  have hpart_le (q : idx) (φp : ℂ → ℝ) (hφ_cont : Continuous φp)
      (hφ_le : ∀ z : ℂ, |φp z| ≤ ‖z‖) (hφ_int : ∫ z, φp (T q z) ∂μ = φp (M q)) :
      P.real {w | ε ≤ |(1 / (m : ℝ)) * (∑ k : Fin m, φp (T q (w k))) - φp (M q)|} ≤
        24 / ((m : ℝ) * ε ^ 2) := by
    have hsq := four_coord_sq_integrable_and_le q.1 q.2.1 q.2.2.1 q.2.2.2
    have hpt (z : Fin n → ℂ) : (φp (T q z)) ^ 2 ≤ ‖T q z‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hφ_le (T q z)) 2
    have hf2 : Integrable (fun z ↦ (φp (T q z)) ^ 2) μ :=
      Integrable.mono' hsq.1 (Continuous.aestronglyMeasurable ((hφ_cont.comp (by fun_prop)).pow 2))
        (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt z)
    have hch := chebyshev_avg_pi μ hm1 (hφ_cont.comp (by fun_prop)).aestronglyMeasurable hf2 hε
    dsimp only [Function.comp_apply] at hch; rw [hφ_int] at hch
    exact hch.trans (div_le_div_of_nonneg_right
      ((integral_mono hf2 hsq.1 hpt).trans hsq.2) (by positivity))
  have hBre_le (q : idx) : P.real (Bre q) ≤ 24 / ((m : ℝ) * ε ^ 2) :=
    hpart_le q Complex.re Complex.continuous_re Complex.abs_re_le_norm
      (by simpa only [RCLike.re_eq_complex_re, (hT_int q).2] using integral_re (hT_int q).1)
  have hBim_le (q : idx) : P.real (Bim q) ≤ 24 / ((m : ℝ) * ε ^ 2) :=
    hpart_le q Complex.im Complex.continuous_im Complex.abs_im_le_norm
      (by simpa only [RCLike.im_eq_complex_im, (hT_int q).2] using integral_im (hT_int q).1)
  let Ball : Set (Fin m → Fin n → ℂ) := ⋃ q ∈ (Finset.univ : Finset idx), (Bre q ∪ Bim q)
  have hBall_le : P.real Ball ≤ 1 / (n : ℝ) ^ 2 := by
    have hterm (q : idx) : P.real (Bre q ∪ Bim q) ≤ 48 / ((m : ℝ) * ε ^ 2) := by
      linarith [measureReal_union_le (μ := P) (Bre q) (Bim q), hBre_le q, hBim_le q,
        show (24 : ℝ) / ((m : ℝ) * ε ^ 2) + 24 / ((m : ℝ) * ε ^ 2) = 48 / ((m : ℝ) * ε ^ 2) by ring]
    have hsum : P.real Ball ≤ ∑ _q : idx, 48 / ((m : ℝ) * ε ^ 2) := by
      rw [measureReal_def]
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
        (measure_biUnion_finset_le (Finset.univ : Finset idx) _)).trans ?_
      rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
      exact Finset.sum_le_sum fun q _ ↦ hterm q
    have hcard : (Fintype.card idx : ℝ) = (n : ℝ) ^ 4 := by
      simp only [idx, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
    have hsimp : ∑ _q : idx, 48 / ((m : ℝ) * ε ^ 2) = 7680000 * (n : ℝ) ^ 8 / (m : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      dsimp only [ε]; field_simp [hm_pos.ne', hn_pos.ne']; ring
    rw [hsimp] at hsum; refine hsum.trans ?_
    rw [div_le_div_iff₀ hm_pos (sq_pos_of_pos hn_pos)]
    nlinarith [pow_pos hn_pos 10,
      show 7680000 * (n : ℝ) ^ 8 * (n : ℝ) ^ 2 = 7680000 * (n : ℝ) ^ 10 by ring]
  refine measureReal_univ_sub_le_of_union P (fun w ↦ ?_) hBall_le
  by_cases hw : w ∈ Ball
  · exact Or.inr hw
  · left
    have hcoord (i j l p : Fin n) :
        ‖((1 / (m : ℝ) : ℝ) : ℂ) * (∑ k : Fin m, w k i * star (w k j) * w k l * star (w k p)) -
          M (i, j, l, p)‖ ≤ 2 * ε := by
      let q : idx := (i, j, l, p)
      have hre_lt : |(1 / (m : ℝ)) * (∑ k : Fin m, (T q (w k)).re) - (M q).re| ≤ ε := by
        by_contra h; push Not at h
        exact hw (Set.mem_iUnion₂.mpr ⟨q, Finset.mem_univ q, Or.inl h.le⟩)
      have him_lt : |(1 / (m : ℝ)) * (∑ k : Fin m, (T q (w k)).im) - (M q).im| ≤ ε := by
        by_contra h; push Not at h
        exact hw (Set.mem_iUnion₂.mpr ⟨q, Finset.mem_univ q, Or.inr h.le⟩)
      set Z : ℂ := ((1 / (m : ℝ) : ℝ) : ℂ) * (∑ k : Fin m, T q (w k)) - M q
      have hZ_re : Z.re = (1 / (m : ℝ)) * (∑ k : Fin m, (T q (w k)).re) - (M q).re := by
        simp [Z, Complex.re_sum]
      have hZ_im : Z.im = (1 / (m : ℝ)) * (∑ k : Fin m, (T q (w k)).im) - (M q).im := by
        simp [Z, Complex.im_sum]
      have hsq : ‖Z‖ ^ 2 ≤ (|Z.re| + |Z.im|) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_abs Z.re, sq_abs Z.im, abs_nonneg Z.re, abs_nonneg Z.im]
      have hnorm_le : ‖Z‖ ≤ |Z.re| + |Z.im| := by
        nlinarith [norm_nonneg Z, abs_nonneg Z.re, abs_nonneg Z.im]
      rw [hZ_re, hZ_im] at hnorm_le; linarith
    have hQE (a b c d : EuclideanSpace ℂ (Fin n)) :
        ‖((1 / (m : ℝ) : ℝ) : ℂ) * (∑ k : Fin m,
            ⟪a, WithLp.toLp 2 (w k)⟫_ℂ * star ⟪b, WithLp.toLp 2 (w k)⟫_ℂ *
              ⟪c, WithLp.toLp 2 (w k)⟫_ℂ * star ⟪d, WithLp.toLp 2 (w k)⟫_ℂ) -
          (⟪a, b⟫_ℂ * ⟪c, d⟫_ℂ + ⟪a, d⟫_ℂ * ⟪c, b⟫_ℂ)‖ ≤
          (1 / 200 : ℝ) * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
      have h := four_vector_avg_approx (ε := 2 * ε) (by positivity) hcoord a b c d
      have hconst : (n : ℝ) ^ 2 * (2 * ε) = 1 / 200 := by
        dsimp only [ε]; field_simp [hn_pos.ne']; ring
      simpa only [hconst] using h
    intro x hx φ hφ; exact wirtinger_large_m_deterministic hn hxs hQE hx hφ

end LargeMRegularity

/-! ### 5. Full Wirtinger Local Regularity Theorem -/

section MainTheorem

private lemma large_poly_exp_le_inv_sq {n : ℕ} (hn : 300 ≤ n) :
    (8000000 : ℝ) * (n : ℝ) ^ 10 * Real.exp (-(n : ℝ)) ≤ 1 / (n : ℝ) ^ 2 := by
  have hn300 : (300 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have h1 : 4 * (n : ℝ) ≤ Real.exp ((n : ℝ) / 12) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (n : ℝ) / 12 by positivity) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one] at hsum
    have h0 : 0 ≤ (1 : ℝ) + (n : ℝ) / 12 + ((n : ℝ) / 12) ^ 2 / 2 := by positivity
    nlinarith [show ((n : ℝ) / 12) ^ 3 / 6 ≤ Real.exp ((n : ℝ) / 12) by linarith]
  have hpow : (4 * (n : ℝ)) ^ 12 ≤ Real.exp (n : ℝ) := by
    have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * n) h1 12
    rwa [← Real.exp_nat_mul, show ((12 : ℕ) : ℝ) * ((n : ℝ) / 12) = (n : ℝ) by ring] at h2
  have h8e6 : (8000000 : ℝ) * (n : ℝ) ^ 12 ≤ Real.exp (n : ℝ) := by
    nlinarith [pow_pos hn_pos 12, show (4 * (n : ℝ)) ^ 12 = 16777216 * (n : ℝ) ^ 12 by ring]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hn_pos)]
  linarith [show (8000000 : ℝ) * (n : ℝ) ^ 10 * (n : ℝ) ^ 2 = (8000000 : ℝ) * (n : ℝ) ^ 12 by ring]

/-- Full Wirtinger flow local regularity theorem for complex-Gaussian phase retrieval: for all
`n ≥ 1` and `m ≥ C n log n`, the local regularity condition holds uniformly over
`phaseDist x x_s ≤ 1 / 8` with failure probability at most `C_prob / n²`. -/
theorem wirtinger_local_regularity_theorem :
    ∃ C > 0, ∃ β₀ > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
        ∀ {x_s : EuclideanSpace ℂ (Fin n)}, ‖x_s‖ = 1 →
          1 - C_prob / (n : ℝ) ^ 2 ≤
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ |
                let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
                let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
                ∀ x : EuclideanSpace ℂ (Fin n), phaseDist x x_s ≤ 1 / 8 →
                  ∀ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s →
                    (1 / 8 : ℝ) * phaseDist x x_s ^ 2 +
                        (1 / (β₀ * (n : ℝ))) * ‖phaseQuarticGrad v b x‖ ^ 2 ≤
                      (⟪x - Complex.exp ((φ : ℂ) * Complex.I) • x_s,
                        phaseQuarticGrad v b x⟫_ℂ).re} := by
  obtain ⟨C₁, hC₁, C_prob₁, hCp₁, hcurv⟩ := wirtinger_local_curvature_unit
  obtain ⟨C₂, hC₂, c₂, hc₂, hcov⟩ := sample_covariance_concentration
  obtain ⟨C₃, hC₃, hspec⟩ :=
    spectralInitMatrix_opNorm_concentration_prob_m (δ := 1 / 2) (by norm_num)
  let C : ℝ := max (max C₁ (2 * C₂)) (max C₃ 1)
  let C_prob : ℝ := max 90000 (C_prob₁ + 8 / c₂ ^ 2 + 5)
  refine ⟨C, by positivity, 1000, by norm_num, C_prob, by positivity,
    fun {n m} hn hm hCm {x_s} hxs ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  by_cases hn300 : n < 300
  · have hn_le : (n : ℝ) ≤ 300 := by exact_mod_cast hn300.le
    have hle0 : 1 - C_prob / (n : ℝ) ^ 2 ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hn))]
      nlinarith [le_max_left (90000 : ℝ) (C_prob₁ + 8 / c₂ ^ 2 + 5)]
    exact hle0.trans ENNReal.toReal_nonneg
  · push Not at hn300
    by_cases hlarge : (8000000 : ℝ) * (n : ℝ) ^ 10 ≤ (m : ℝ)
    · have h1 := wirtinger_local_regularity_large_m hn hlarge hxs
      have hCp1 : (1 : ℝ) ≤ C_prob := (by norm_num : (1 : ℝ) ≤ 90000).trans (le_max_left _ _)
      linarith [div_le_div_of_nonneg_right hCp1 (sq_nonneg (n : ℝ))]
    · push Not at hlarge
      have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_300_le hn300
      have hCm_le {K : ℝ} (hK : K ≤ C) : K * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))
          (by linarith)).trans hCm
      have hC₁m := hCm_le ((le_max_left C₁ _).trans (le_max_left _ _))
      have hC₂m : C₂ * (n : ℝ) ≤ (m : ℝ) := by
        have h1 := hCm_le ((le_max_right C₁ (2 * C₂)).trans (le_max_left _ _))
        nlinarith [mul_nonneg hC₂.le (Nat.cast_nonneg (α := ℝ) n)]
      have hC₃m := hCm_le ((le_max_left C₃ 1).trans (le_max_right _ _))
      have hnm : (n : ℝ) ≤ (m : ℝ) := by
        have h1 := hCm_le ((le_max_right C₃ 1).trans (le_max_right _ _)); nlinarith
      let E1 : Set (Fin m → Fin n → ℂ) :=
        {w |
          let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
          let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
          ∀ x : EuclideanSpace ℂ (Fin n), phaseDist x x_s ≤ 1 / 8 →
            ∀ φ : ℝ, ‖x - Complex.exp ((φ : ℂ) * Complex.I) • x_s‖ = phaseDist x x_s →
              let h := x - Complex.exp ((φ : ℂ) * Complex.I) • x_s
              (1 / 4 : ℝ) * phaseDist x x_s ^ 2 +
                  (1 / 10 : ℝ) * ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, h⟫_ℂ‖ ^ 4) ≤
                (⟪h, phaseQuarticGrad v b x⟫_ℂ).re}
      let E2 : Set (Fin m → Fin n → ℂ) :=
        {w |
          let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
          (∀ y : EuclideanSpace ℂ (Fin n),
            |(1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, y⟫_ℂ‖ ^ 2 - ‖y‖ ^ 2| ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
          Submodule.span ℂ (Set.range v) = ⊤}
      let E3 : Set (Fin m → Fin n → ℂ) :=
        {w | ∀ y : EuclideanSpace ℂ (Fin n),
          |(1 / (m : ℝ)) * ∑ k : Fin m,
              ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 (w k), y⟫_ℂ‖ ^ 2 -
            (‖y‖ ^ 2 + ‖⟪x_s, y⟫_ℂ‖ ^ 2)| ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2}
      let B4 : Set (Fin m → Fin n → ℂ) :=
        {w | ¬ ∀ k : Fin m, ‖⟪x_s, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2 ≤ (n : ℝ)}
      let B5 : Set (Fin m → Fin n → ℂ) :=
        {w | ¬ ∀ k : Fin m, ‖WithLp.toLp 2 (w k)‖ ^ 2 ≤ 16 * (n : ℝ)}
      have hE1_meas : MeasurableSet E1 := by
        dsimp only [E1]; simp only [Set.ofPred_forall]
        exact (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
          isClosed_iInter fun φ ↦ isClosed_iInter fun _ ↦
            isClosed_le (by fun_prop) (Complex.continuous_re.comp (continuous_const.inner
              (by simp_rw [phaseQuarticGrad_def]; fun_prop)))).measurableSet
      have hE2_meas : MeasurableSet E2 := by
        have hEq : E2 = ⋂ y : EuclideanSpace ℂ (Fin n), {w : Fin m → Fin n → ℂ |
            |(1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪WithLp.toLp 2 (w k), y⟫_ℂ‖ ^ 2 - ‖y‖ ^ 2| ≤
              (1 / 2 : ℝ) * ‖y‖ ^ 2} := by
          ext w; simp only [E2, Set.mem_ofPred_eq, Set.mem_iInter]
          refine ⟨fun h ↦ h.1, fun hquad ↦ ⟨hquad, ?_⟩⟩
          rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]; intro y hy
          have hzero : ∑ k : Fin m, ‖⟪WithLp.toLp 2 (w k), y⟫_ℂ‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by
              simp [(Submodule.mem_orthogonal _ _).mp hy (WithLp.toLp 2 (w k))
                (Submodule.subset_span ⟨k, rfl⟩)]
          have hbd := hquad y
          rw [hzero, mul_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)] at hbd
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖y‖]))
        rw [hEq]
        exact (isClosed_iInter fun y ↦ isClosed_le (by fun_prop) continuous_const).measurableSet
      have hE3_meas : MeasurableSet E3 := by
        dsimp only [E3]; simp only [Set.ofPred_forall]
        exact (isClosed_iInter fun y ↦ isClosed_le (by fun_prop) continuous_const).measurableSet
      have hB1 : P.real E1ᶜ ≤ C_prob₁ / (n : ℝ) ^ 2 :=
        (measureReal_compl_le_of_one_sub_le P hE1_meas (hcurv hn2 hm hC₁m hxs)).trans
          (div_le_div_of_nonneg_left hCp₁.le (sq_pos_of_pos hn_pos) (by nlinarith))
      have hB2 : P.real E2ᶜ ≤ (8 / c₂ ^ 2) / (n : ℝ) ^ 2 := by
        have h1 := measureReal_compl_le_of_one_sub_le P hE2_meas (hcov hn hm hC₂m)
        have h2 : 2 * Real.exp (-c₂ * (m : ℝ)) ≤ (8 / c₂ ^ 2) / (m : ℝ) ^ 2 :=
          (mul_le_mul_of_nonneg_left (exp_neg_mul_le_div_sq hc₂ hm_pos) zero_le_two).trans_eq
            (by ring)
        exact (h1.trans h2).trans
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos) (by nlinarith))
      have hB3 : P.real E3ᶜ ≤ 3 / (n : ℝ) ^ 2 :=
        (measureReal_compl_le_of_one_sub_le P hE3_meas (hspec hn2 hm hC₃m hxs)).trans
          (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hn_pos) (by nlinarith))
      have hB4 : P.real B4 ≤ 1 / (n : ℝ) ^ 2 :=
        ((measureReal_exists_norm_inner_sq_gt_le (m := m) hxs (Nat.cast_nonneg n)).trans
          (mul_le_mul_of_nonneg_right hlarge.le (Real.exp_pos _).le)).trans
          (large_poly_exp_le_inv_sq hn300)
      have hB5 : P.real B5 ≤ 1 / (n : ℝ) ^ 2 :=
        ((max_norm_sq_properComplexGaussian_le (n := n) (m := m) hn).trans
          ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg m)).trans
            (mul_le_mul_of_nonneg_right hlarge.le (Real.exp_pos _).le))).trans
          (large_poly_exp_le_inv_sq hn300)
      let Ball := E1ᶜ ∪ (E2ᶜ ∪ (E3ᶜ ∪ (B4 ∪ B5)))
      have hBall : P.real Ball ≤ C_prob / (n : ℝ) ^ 2 := by
        have hsum : C_prob₁ / (n : ℝ) ^ 2 + (8 / c₂ ^ 2) / (n : ℝ) ^ 2 +
            3 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 ≤ C_prob / (n : ℝ) ^ 2 :=
          (by ring : _ = (C_prob₁ + 8 / c₂ ^ 2 + 5) / (n : ℝ) ^ 2).trans_le
            (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        linarith [measureReal_union_le (μ := P) E1ᶜ (E2ᶜ ∪ (E3ᶜ ∪ (B4 ∪ B5))),
          measureReal_union_le (μ := P) E2ᶜ (E3ᶜ ∪ (B4 ∪ B5)),
          measureReal_union_le (μ := P) E3ᶜ (B4 ∪ B5), measureReal_union_le (μ := P) B4 B5]
      refine measureReal_univ_sub_le_of_union P (fun w ↦ ?_) hBall
      by_cases hw : w ∈ Ball
      · exact Or.inr hw
      · left
        have hw1 : w ∈ E1 := by by_contra h; exact hw (Or.inl h)
        have hw2 : w ∈ E2 := by by_contra h; exact hw (Or.inr (Or.inl h))
        have hw3 : w ∈ E3 := by by_contra h; exact hw (Or.inr (Or.inr (Or.inl h)))
        have hw4 : ∀ k : Fin m, ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖ ^ 2 ≤ (n : ℝ) := by
          by_contra h; exact hw (Or.inr (Or.inr (Or.inr (Or.inl (by
            simpa only [B4, Set.mem_ofPred_eq, norm_inner_symm x_s] using h)))))
        have hw5 : ∀ k : Fin m, ‖WithLp.toLp 2 (w k)‖ ^ 2 ≤ 16 * (n : ℝ) := by
          by_contra h; exact hw (Or.inr (Or.inr (Or.inr (Or.inr h))))
        have hcov_w (y : EuclideanSpace ℂ (Fin n)) :
            (1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪WithLp.toLp 2 (w k), y⟫_ℂ‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by
          nlinarith [(abs_le.mp (hw2.1 y)).2, sq_nonneg ‖y‖]
        have hspec_w (y : EuclideanSpace ℂ (Fin n)) :
            (1 / (m : ℝ)) * ∑ k : Fin m,
              ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 (w k), y⟫_ℂ‖ ^ 2 ≤
              3 * ‖y‖ ^ 2 := by
          have h2 := norm_inner_le_norm (𝕜 := ℂ) x_s y; rw [hxs, one_mul] at h2
          have hcs : ‖⟪x_s, y⟫_ℂ‖ ^ 2 ≤ ‖y‖ ^ 2 := by
            nlinarith [norm_nonneg ⟪x_s, y⟫_ℂ, norm_nonneg y]
          nlinarith [(abs_le.mp (hw3 y)).2, sq_nonneg ‖y‖]
        intro x hx φ hφ
        have hcurv_x := hw1 x hx φ hφ
        have hsmooth_x := wirtinger_local_smoothness_moderate_m hm hxs hcov_w hspec_w hw4 hw5 hx hφ
        set d2 : ℝ := phaseDist x x_s ^ 2
        set q4 : ℝ := (1 / (m : ℝ)) *
          ∑ k : Fin m, ‖⟪WithLp.toLp 2 (w k), x - Complex.exp ((φ : ℂ) * Complex.I) • x_s⟫_ℂ‖ ^ 4
        have hd2_nn : 0 ≤ d2 := sq_nonneg _
        have hq4_nn : 0 ≤ q4 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity)
        have hdiv_g : (1 / (1000 * (n : ℝ))) *
            ‖phaseQuarticGrad (fun k ↦ WithLp.toLp 2 (w k))
              (fun k ↦ ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖) x‖ ^ 2 ≤
            (96 / 1000 : ℝ) * d2 + (42 / 1000 : ℝ) * q4 :=
          (mul_le_mul_of_nonneg_left hsmooth_x (by positivity)).trans_eq
            (by dsimp only [q4]; field_simp [hn_pos.ne', hm_pos.ne'])
        linarith

end MainTheorem

end PaperLib.Optimization
