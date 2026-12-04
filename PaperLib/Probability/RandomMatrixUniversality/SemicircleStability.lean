module

public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent

import TauCeti.Analysis.Matrix.Resolvent.Stability

/-!
# Semicircle Transform Bounds and Self-Consistent Stability

Under standard Lean axioms, deterministic stability infrastructure for the local semicircle law:

* Upper-half-plane semicircle bounds (`norm_semicircle_lt_one`, `norm_sq_semicircle_le_im_div_im`,
  `norm_semicircle_le_inv_im`, `norm_semicircle_ge`, `im_semicircle_div_im_ge`,
  `two_mul_im_semicircle_le_stabilityDenom`).
* Local control scale `localScale N z`, vertical monotonicity of `‖2 m + z‖` and `localScale`,
  and local perturbation bounds (`localScale_le_two_mul_of_dist_le`, `norm_semicircle_sub_le`).
* Exact averaged semicircle residual identity (`semicircleResidual_avg_eq`), mean-zero `ℓ^∞`
  contraction (`norm_variance_mulVec_le_of_sum_eq_zero`), mean-zero stability
  (`norm_sub_avg_le_of_schur`), large-`η` base bound (`norm_sub_semicircle_le_of_large_im`),
  vertical-grid continuity dichotomy (`vertical_grid_continuity_dichotomy`), and the optimal
  averaged-law algebraic bound (`averaged_bound_of_dichotomy`).
-/

public section
noncomputable section

open Complex MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal NNReal

namespace ProbabilityTheory

/-! ### Semicircle transform bounds and local scale monotonicity/perturbation -/

section SemicircleBounds

private lemma semicircle_quad_eq {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (semicircleReal 0 1) z * resolventTransform (semicircleReal 0 1) z +
      z * resolventTransform (semicircleReal 0 1) z + 1 = 0 := by
  have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at h
  simpa only [ofReal_zero, sub_zero, NNReal.coe_one, ofReal_one, one_mul] using h

/-- Standard semicircle Stieltjes transform has modulus `< 1` in the upper half-plane. -/
theorem norm_semicircle_lt_one {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ < 1 := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hm_ne : m ≠ 0 := fun h0 ↦ by simp [h0] at hm_im
  have hquad : m * m + z * m + 1 = 0 := semicircle_quad_eq hz
  have hz_eq : z = -(m + m⁻¹) := mul_right_cancel₀ hm_ne <| by
    rw [neg_mul, add_mul, inv_mul_cancel₀ hm_ne]; linear_combination hquad
  have him : z.im = m.im * ((Complex.normSq m)⁻¹ - 1) := by
    have h1 := congrArg Complex.im hz_eq; rw [neg_im, add_im, Complex.inv_im] at h1
    rw [h1]; ring
  have hnsq_lt : Complex.normSq m < 1 :=
    (one_lt_inv₀ (Complex.normSq_pos.mpr hm_ne)).mp (by nlinarith)
  rw [Complex.normSq_eq_norm_sq] at hnsq_lt; nlinarith [norm_nonneg m]

/-- Exact imaginary-part lower ratio `‖m_sc(z)‖² ≤ Im m_sc(z) / z.im` for `0 < z.im`. -/
theorem norm_sq_semicircle_le_im_div_im {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ^ 2 ≤
      (resolventTransform (semicircleReal 0 1) z).im / z.im := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hm_ne : m ≠ 0 := fun h0 ↦ by simp [h0] at hm_im
  have hquad : m * m + z * m + 1 = 0 := semicircle_quad_eq hz
  have hz_eq : z = -(m + m⁻¹) := mul_right_cancel₀ hm_ne <| by
    rw [neg_mul, add_mul, inv_mul_cancel₀ hm_ne]; linear_combination hquad
  have him : z.im = m.im * ((Complex.normSq m)⁻¹ - 1) := by
    have h1 := congrArg Complex.im hz_eq; rw [neg_im, add_im, Complex.inv_im] at h1
    rw [h1]; ring
  rw [Complex.normSq_eq_norm_sq] at him
  have hlt : z.im ≤ m.im * (‖m‖ ^ 2)⁻¹ := by nlinarith
  rw [le_div_iff₀ hz]
  have hmul := mul_le_mul_of_nonneg_left hlt (sq_nonneg ‖m‖)
  rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hm_ne)), mul_one] at hmul
  linarith

/-- Upper bound `‖m_sc(z)‖ ≤ z.im⁻¹` for `0 < z.im`. -/
theorem norm_semicircle_le_inv_im {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ≤ z.im⁻¹ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hsq := norm_sq_semicircle_le_im_div_im hz
  have him : m.im ≤ ‖m‖ := (le_abs_self _).trans (Complex.abs_im_le_norm m)
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr (resolventTransform_semicircleReal_ne_zero hz)
  have h1 : ‖m‖ ^ 2 ≤ ‖m‖ / z.im := hsq.trans (div_le_div_of_nonneg_right him hz.le)
  rw [sq, div_eq_mul_inv] at h1
  exact le_of_mul_le_mul_left h1 hm_pos

/-- Uniform lower bound `(1 + E₀ + η₁)⁻¹ ≤ ‖m_sc(z)‖` on `|z.re| ≤ E₀, 0 < z.im ≤ η₁`. -/
theorem norm_semicircle_ge {z : ℂ} {E₀ η₁ : ℝ} (hz : 0 < z.im) (hE : |z.re| ≤ E₀)
    (hη : z.im ≤ η₁) : (1 + E₀ + η₁)⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hquad : m * m + z * m + 1 = 0 := semicircle_quad_eq hz
  have hone : (1 : ℂ) = -m * (m + z) := by linear_combination hquad
  have hnorm1 : (1 : ℝ) = ‖m‖ * ‖m + z‖ := by
    simpa [norm_mul, norm_neg] using congrArg norm hone
  have hmz : ‖m + z‖ ≤ 1 + E₀ + η₁ := by
    have hz_le : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz] at hz_le
    exact (norm_add_le m z).trans (by linarith [norm_semicircle_lt_one hz])
  have hpos : 0 < 1 + E₀ + η₁ := by linarith [abs_nonneg z.re]
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr (resolventTransform_semicircleReal_ne_zero hz)
  have hle : 1 ≤ ‖m‖ * (1 + E₀ + η₁) :=
    hnorm1.trans_le (mul_le_mul_of_nonneg_left hmz (norm_nonneg _))
  rw [inv_le_iff_one_le_mul₀ hpos]
  linarith

/-- Uniform lower bound `(1 + E₀ + η₁)⁻² ≤ Im m_sc(z) / z.im` on `|z.re| ≤ E₀, 0 < z.im ≤ η₁`. -/
theorem im_semicircle_div_im_ge {z : ℂ} {E₀ η₁ : ℝ} (hz : 0 < z.im) (hE : |z.re| ≤ E₀)
    (hη : z.im ≤ η₁) :
    ((1 + E₀ + η₁)⁻¹) ^ 2 ≤ (resolventTransform (semicircleReal 0 1) z).im / z.im :=
  (pow_le_pow_left₀ (by linarith [inv_pos.mpr (show 0 < 1 + E₀ + η₁ by linarith [abs_nonneg z.re])])
    (norm_semicircle_ge hz hE hη) 2).trans (norm_sq_semicircle_le_im_div_im hz)

/-- Stability denominator bound `2 * Im m_sc(z) ≤ ‖semicircleStabilityDenom 0 1 z‖`. -/
theorem two_mul_im_semicircle_le_stabilityDenom {z : ℂ} (hz : 0 < z.im) :
    2 * (resolventTransform (semicircleReal 0 1) z).im ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  have him : (semicircleStabilityDenom 0 1 z).im =
      2 * (resolventTransform (semicircleReal 0 1) z).im + z.im := by
    simp [semicircleStabilityDenom_def]
  have hle : 2 * (resolventTransform (semicircleReal 0 1) z).im ≤
      (semicircleStabilityDenom 0 1 z).im := by linarith
  exact hle.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))

/-- Local control scale `Ψ_N(z) = √(Im m_sc(z) / (N * Im z)) + (N * Im z)⁻¹`. -/
def localScale (N : ℕ) (z : ℂ) : ℝ :=
  Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
    ((N : ℝ) * z.im)⁻¹

/-- Definitional expansion of `ProbabilityTheory.localScale`. -/
theorem localScale_def (N : ℕ) (z : ℂ) :
    localScale N z =
      Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
        ((N : ℝ) * z.im)⁻¹ := (rfl)

@[simp, grind =] theorem localScale_zero (z : ℂ) : localScale 0 z = 0 := by
  simp [localScale_def]

theorem localScale_pos {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) : 0 < localScale N z := by
  rw [localScale_def]
  exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
    (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hN) hz))

/-- Uniform lower bound `((1 + E₀ + η₁) * √N)⁻¹ ≤ localScale N z`. -/
theorem inv_sqrt_le_localScale {N : ℕ} (hN : 0 < N) {z : ℂ} {E₀ η₁ : ℝ} (hz : 0 < z.im)
    (hE : |z.re| ≤ E₀) (hη : z.im ≤ η₁) :
    (1 + E₀ + η₁)⁻¹ * (Real.sqrt N)⁻¹ ≤ localScale N z := by
  rw [localScale_def]
  have h1 := im_semicircle_div_im_ge hz hE hη
  have hpos : 0 < 1 + E₀ + η₁ := by linarith [abs_nonneg z.re]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiv : ((1 + E₀ + η₁)⁻¹ * (Real.sqrt N)⁻¹) ^ 2 ≤
      (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) := by
    rw [mul_pow, inv_pow (Real.sqrt N), Real.sq_sqrt hNpos.le,
      div_mul_eq_div_div_swap, div_eq_mul_inv _ (N : ℝ)]
    exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hNpos.le)
  have hsqrt : (1 + E₀ + η₁)⁻¹ * (Real.sqrt N)⁻¹ ≤
      Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) :=
    (Real.le_sqrt (by positivity) (by
      have := im_resolventTransform_pos (μ := semicircleReal 0 1)
        (IsProbabilityMeasure.ne_zero _) hz
      positivity)).mpr hdiv
  linarith [inv_nonneg.mpr (mul_pos hNpos hz).le]

/-- Vertical monotonicity of `‖semicircleStabilityDenom 0 1 (E + i η)‖` in `η > 0`. -/
theorem norm_stabilityDenom_mono_im (E : ℝ) {η η' : ℝ} (hη : 0 < η) (hle : η ≤ η') :
    ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η : ℂ) * I)‖ ≤
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η' : ℂ) * I)‖ := by
  have hη' : 0 < η' := lt_of_lt_of_le hη hle
  set z : ℂ := (E : ℂ) + (η : ℂ) * I
  set z' : ℂ := (E : ℂ) + (η' : ℂ) * I
  have hz : 0 < z.im := by simpa [z] using hη
  have hz' : 0 < z'.im := by simpa [z'] using hη'
  rw [norm_semicircleStabilityDenom hz, norm_semicircleStabilityDenom hz']
  refine Real.sqrt_le_sqrt ?_
  have hfac (w : ℂ) : (w - (0 : ℝ)) ^ 2 - 4 * ((1 : ℝ≥0) : ℂ) = (w - 2) * (w + 2) := by
    simp; ring
  rw [hfac z, hfac z', norm_mul, norm_mul]
  have hnorm_le (c : ℝ) : ‖z + (c : ℂ)‖ ≤ ‖z' + (c : ℂ)‖ := by
    have hsq : ‖z + (c : ℂ)‖ ^ 2 ≤ ‖z' + (c : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [z, z', add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add]
      nlinarith
    nlinarith [norm_nonneg (z + (c : ℂ)), norm_nonneg (z' + (c : ℂ))]
  have h1 : ‖z - 2‖ ≤ ‖z' - 2‖ := by simpa [sub_eq_add_neg] using hnorm_le (-2)
  have h2 : ‖z + 2‖ ≤ ‖z' + 2‖ := by simpa using hnorm_le 2
  exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

/-- Vertical antitone property of `Im m_sc(E + i η) / η` in `η > 0`. -/
theorem im_semicircle_div_im_antitone (E : ℝ) {η η' : ℝ} (hη : 0 < η) (hle : η ≤ η') :
    (resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η' : ℂ) * I)).im / η' ≤
      (resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * I)).im / η := by
  have hη' : 0 < η' := lt_of_lt_of_le hη hle
  have hint (s : ℝ) (hs : 0 < s) :
      Integrable (fun x : ℝ ↦ ((x - E) ^ 2 + s ^ 2)⁻¹) (semicircleReal 0 1) := by
    refine (integrable_const (s ^ 2)⁻¹).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact inv_anti₀ (sq_pos_of_pos hs) (by linarith [sq_nonneg (x - E)])
  have hform (s : ℝ) (hs : 0 < s) :
      (resolventTransform (semicircleReal 0 1) ((E : ℂ) + (s : ℂ) * I)).im / s =
        ∫ x : ℝ, ((x - E) ^ 2 + s ^ 2)⁻¹ ∂(semicircleReal 0 1) := by
    rw [MeasureTheory.im_resolventTransform]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    simp_rw [div_eq_mul_inv]
    rw [integral_const_mul, mul_comm s, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
  rw [hform η' hη', hform η hη]
  exact integral_mono (hint η' hη') (hint η hη) fun x ↦
    inv_anti₀ (by positivity) (by nlinarith)

/-- Vertical antitone property of `localScale N (E + i η)` in `η > 0`. -/
theorem localScale_antitone_im (N : ℕ) (E : ℝ) {η η' : ℝ} (hη : 0 < η) (hle : η ≤ η') :
    localScale N ((E : ℂ) + (η' : ℂ) * I) ≤ localScale N ((E : ℂ) + (η : ℂ) * I) := by
  rw [localScale_def, localScale_def]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add]
  refine add_le_add ?_ ?_
  · refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right (im_semicircle_div_im_antitone E hη hle) (Nat.cast_nonneg N)
  · by_cases hN : N = 0
    · simp [hN]
    · exact inv_anti₀ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) hη)
        (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N))

/-- Local stability of `localScale N`: if `‖z' - z‖ ≤ z.im / 4`, then
`localScale N z' ≤ 2 * localScale N z`. -/
theorem localScale_le_two_mul_of_dist_le (N : ℕ) {z z' : ℂ} (hz : 0 < z.im)
    (hdist : ‖z' - z‖ ≤ z.im / 4) : localScale N z' ≤ 2 * localScale N z := by
  have him_diff : |z'.im - z.im| ≤ z.im / 4 :=
    (Complex.abs_im_le_norm (z' - z)).trans hdist
  have hre_diff : |z'.re - z.re| ≤ z.im / 4 :=
    (Complex.abs_re_le_norm (z' - z)).trans hdist
  have hz'_ge : 3 / 4 * z.im ≤ z'.im := by linarith [(abs_le.mp him_diff).1]
  have hz' : 0 < z'.im := by linarith
  have hratio : (resolventTransform (semicircleReal 0 1) z').im / z'.im ≤
      2 * ((resolventTransform (semicircleReal 0 1) z).im / z.im) := by
    have hform (w : ℂ) (hw : 0 < w.im) :
        (resolventTransform (semicircleReal 0 1) w).im / w.im =
          ∫ x : ℝ, ((x - w.re) ^ 2 + w.im ^ 2)⁻¹ ∂(semicircleReal 0 1) := by
      rw [MeasureTheory.im_resolventTransform]
      simp_rw [div_eq_mul_inv]
      rw [integral_const_mul, mul_comm w.im, mul_assoc, mul_inv_cancel₀ hw.ne', mul_one]
    have hint (w : ℂ) (hw : 0 < w.im) :
        Integrable (fun x : ℝ ↦ ((x - w.re) ^ 2 + w.im ^ 2)⁻¹) (semicircleReal 0 1) := by
      refine (integrable_const (w.im ^ 2)⁻¹).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      exact inv_anti₀ (sq_pos_of_pos hw) (by linarith [sq_nonneg (x - w.re)])
    rw [hform z' hz', hform z hz, ← integral_const_mul]
    refine integral_mono (hint z' hz') ((hint z hz).const_mul 2) fun x ↦ ?_
    have hden : (x - z.re) ^ 2 + z.im ^ 2 ≤ 2 * ((x - z'.re) ^ 2 + z'.im ^ 2) := by
      have hre_sq : (z'.re - z.re) ^ 2 ≤ (z.im / 4) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_diff 2
      have h1 : (x - z.re) ^ 2 ≤ 2 * (x - z'.re) ^ 2 + 2 * (z'.re - z.re) ^ 2 := by
        nlinarith [sq_nonneg ((x - z'.re) - (z'.re - z.re))]
      nlinarith
    have hinv : (2 * ((x - z'.re) ^ 2 + z'.im ^ 2))⁻¹ ≤ ((x - z.re) ^ 2 + z.im ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hden
    rw [mul_inv] at hinv
    linarith
  rw [localScale_def, localScale_def]
  have hterm1 : Real.sqrt ((resolventTransform (semicircleReal 0 1) z').im / ((N : ℝ) * z'.im)) ≤
      2 * Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) := by
    have h2 : (resolventTransform (semicircleReal 0 1) z').im / ((N : ℝ) * z'.im) ≤
        4 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) := by
      rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
      have hnn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im / z.im :=
        div_nonneg (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le hz.le
      calc (resolventTransform (semicircleReal 0 1) z').im / z'.im / (N : ℝ)
          ≤ (2 * ((resolventTransform (semicircleReal 0 1) z).im / z.im)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hratio (Nat.cast_nonneg N)
        _ ≤ (4 * ((resolventTransform (semicircleReal 0 1) z).im / z.im)) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
        _ = 4 * ((resolventTransform (semicircleReal 0 1) z).im / z.im / (N : ℝ)) := by ring
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    calc Real.sqrt ((resolventTransform (semicircleReal 0 1) z').im / ((N : ℝ) * z'.im))
        ≤ Real.sqrt (4 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))) :=
          Real.sqrt_le_sqrt h2
      _ = 2 * Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) := by
          rw [Real.sqrt_mul (by norm_num), hsqrt4]
  have hterm2 : ((N : ℝ) * z'.im)⁻¹ ≤ 2 * ((N : ℝ) * z.im)⁻¹ := by
    by_cases hN : N = 0
    · simp [hN]
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      rw [inv_eq_one_div, ← div_eq_mul_inv,
        div_le_div_iff₀ (mul_pos hNpos hz') (mul_pos hNpos hz)]
      nlinarith
  linarith

/-- Lipschitz bound for the semicircle Stieltjes transform on the upper half-plane. -/
theorem norm_semicircle_sub_le {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im) :
    ‖resolventTransform (semicircleReal 0 1) z' - resolventTransform (semicircleReal 0 1) z‖ ≤
      ‖z' - z‖ / (z.im * z'.im) := by
  have h := MeasureTheory.norm_resolventTransform_sub_le (μ := semicircleReal 0 1) hz'.ne' hz.ne'
  rw [abs_of_pos hz', abs_of_pos hz, probReal_univ, mul_one, mul_comm z'.im] at h
  exact h

end SemicircleBounds

/-! ### Self-consistent stability, mean-zero `ℓ^∞` contraction, and vertical-grid dichotomy -/

section SelfConsistentStability

private lemma mul_inv_expand {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x * y⁻¹ = 1 - (y - x) / x + (y - x) ^ 2 / (x * y) := by
  field_simp [hx, hy]; ring

private lemma inv_sub_inv_eq {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    y⁻¹ - x⁻¹ = -(y - x) / (x * y) := by
  field_simp [hx, hy]; ring

private lemma rearrange_seven {a b c d e f g : ℂ} (h : -a + b - c = -d - e + f + g) :
    a - e = b - c + d - f - g := by
  linear_combination -h

/-- **Exact averaged semicircle residual identity** around `m_N = (1/N) ∑ G_ii` for any symmetric
variance matrix `S` and Schur error `Υ` with `(G i)⁻¹ = -z - ∑ k, S i k * G k + Υ i`. -/
theorem semicircleResidual_avg_eq {N : ℕ} [NeZero N] {z : ℂ} {S : Fin N → Fin N → ℝ}
    (hSsym : ∀ i j, S i j = S j i) {G Υ : Fin N → ℂ} (hG_ne : ∀ i, G i ≠ 0)
    (hmN_ne : ((N : ℂ)⁻¹ * ∑ i : Fin N, G i) ≠ 0)
    (hschur : ∀ i : Fin N, (G i)⁻¹ = -z - ∑ k : Fin N, (S i k : ℂ) * G k + Υ i) :
    let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, G i
    let u : Fin N → ℂ := fun i ↦ G i - mN
    let d : Fin N → ℝ := fun i ↦ ∑ k : Fin N, S i k
    semicircleResidual 0 1 z mN =
      mN * ((N : ℂ)⁻¹ * ∑ i : Fin N, Υ i) -
        (N : ℂ)⁻¹ * ∑ i : Fin N, u i ^ 2 / (mN * G i) -
        mN * ((N : ℂ)⁻¹ * ∑ k : Fin N, ((d k - 1 : ℝ) : ℂ) * G k) := by
  intro mN u d
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum_u : ∑ i : Fin N, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mN]
    field_simp [hN_ne]; ring
  have hterm (i : Fin N) : mN * (G i)⁻¹ = 1 - u i / mN + u i ^ 2 / (mN * G i) :=
    mul_inv_expand hmN_ne (hG_ne i)
  have hlhs : (N : ℂ)⁻¹ * ∑ i : Fin N, mN * (G i)⁻¹ =
      1 + (N : ℂ)⁻¹ * ∑ i : Fin N, u i ^ 2 / (mN * G i) := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hsum_u,
      zero_div, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, mul_add]
    rw [inv_mul_cancel₀ hN_ne]
  have hSsum : ∑ i : Fin N, ∑ k : Fin N, (S i k : ℂ) * G k =
      ∑ k : Fin N, (d k : ℂ) * G k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    simp only [d, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg Complex.ofReal (hSsym i k)
  have hrhs : (N : ℂ)⁻¹ * ∑ i : Fin N, mN * (G i)⁻¹ =
      -z * mN - mN * mN - mN * ((N : ℂ)⁻¹ * ∑ k : Fin N, ((d k - 1 : ℝ) : ℂ) * G k) +
        mN * ((N : ℂ)⁻¹ * ∑ i : Fin N, Υ i) := by
    rw [← Finset.mul_sum, mul_left_comm]
    simp_rw [hschur, Finset.sum_add_distrib, Finset.sum_sub_distrib, hSsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd_split : ∑ k : Fin N, (d k : ℂ) * G k =
        ∑ k : Fin N, ((d k - 1 : ℝ) : ℂ) * G k + ∑ k : Fin N, G k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    rw [hd_split]
    have hmN_eq : (N : ℂ)⁻¹ * ∑ k : Fin N, G k = mN := rfl
    have hNinv : (N : ℂ)⁻¹ * (N : ℂ) = 1 := inv_mul_cancel₀ hN_ne
    linear_combination -mN * hmN_eq - mN * z * hNinv
  rw [semicircleResidual_def]
  simp only [ofReal_zero, sub_zero, NNReal.coe_one, ofReal_one, one_mul]
  linear_combination hrhs - hlhs

/-- **Mean-zero `ℓ^∞` contraction for flat variance matrices** `S`:
if `α = min c₁ (1/2)` and `∑_j u_j = 0`, then
`‖∑_k S i k * u k‖ ≤ (1 - α + (2 * α + c₃) / N) * U`. -/
theorem norm_variance_mulVec_le_of_sum_eq_zero {N : ℕ} [NeZero N] {c₁ c₃ : ℝ} (hc₁ : 0 < c₁)
    {S : Fin N → Fin N → ℝ} (hSnn : ∀ i j, 0 ≤ S i j)
    (hSlo : ∀ i j, i ≠ j → c₁ / N ≤ S i j)
    (hSrow : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    {u : Fin N → ℂ} (hsum : ∑ k : Fin N, u k = 0) {U : ℝ} (hU : ∀ k, ‖u k‖ ≤ U) (i : Fin N) :
    let α : ℝ := min c₁ (1 / 2)
    ‖∑ k : Fin N, (S i k : ℂ) * u k‖ ≤ (1 - α + (2 * α + c₃) / N) * U := by
  intro α
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hα_pos : 0 < α := lt_min hc₁ (by norm_num)
  have hα_le_c₁ : α ≤ c₁ := min_le_left _ _
  have hU_nn : 0 ≤ U := (norm_nonneg (u i)).trans (hU i)
  let R : Fin N → ℝ := fun k ↦ S i k - (if k = i then 0 else α / N)
  have hR_nn (k : Fin N) : 0 ≤ R k := by
    dsimp only [R]; split_ifs with h
    · simpa using hSnn i k
    · have h1 := hSlo i k (Ne.symm h)
      have h2 : α / N ≤ c₁ / N := div_le_div_of_nonneg_right hα_le_c₁ hNpos.le
      linarith
  have hsplit : ∑ k : Fin N, (S i k : ℂ) * u k =
      ∑ k : Fin N, (R k : ℂ) * u k - ((α / N : ℝ) : ℂ) * u i := by
    have hzero : ∑ k : Fin N, ((α / N : ℝ) : ℂ) * u k = 0 := by
      rw [← Finset.mul_sum, hsum, mul_zero]
    have hdecomp : ∑ k : Fin N, (S i k : ℂ) * u k =
        ∑ k : Fin N, (R k : ℂ) * u k +
          ∑ k : Fin N, ((if k = i then 0 else α / N : ℝ) : ℂ) * u k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [R]; push_cast; ring
    have htail : ∑ k : Fin N, ((if k = i then 0 else α / N : ℝ) : ℂ) * u k =
        -((α / N : ℝ) : ℂ) * u i := by
      have hsub : ∑ k : Fin N, ((if k = i then 0 else α / N : ℝ) : ℂ) * u k =
          (∑ k : Fin N, ((α / N : ℝ) : ℂ) * u k) - ((α / N : ℝ) : ℂ) * u i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun k ↦ ((α / N : ℝ) : ℂ) * u k) (Finset.mem_univ i)]
        have hrest : ∑ k ∈ Finset.univ.erase i, ((if k = i then 0 else α / N : ℝ) : ℂ) * u k =
            ∑ k ∈ Finset.univ.erase i, ((α / N : ℝ) : ℂ) * u k :=
          Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
        rw [hrest]; simp
      rw [hsub, hzero, zero_sub, neg_mul]
    rw [hdecomp, htail]; ring
  have hR_sum : ∑ k : Fin N, R k ≤ 1 - α + (α + c₃) / N := by
    have h1 : ∑ k : Fin N, (if k = i then (0 : ℝ) else α / N) = α - α / N := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      have hrest : ∑ k ∈ Finset.univ.erase i, (if k = i then (0 : ℝ) else α / N) =
          ∑ _k ∈ Finset.univ.erase i, (α / N) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.one_le),
        Nat.cast_one]
      field_simp [hNpos.ne']
    have hrow : ∑ k : Fin N, S i k ≤ 1 + c₃ / N := by linarith [(abs_le.mp (hSrow i)).2]
    have hsub : ∑ k : Fin N, R k =
        (∑ k : Fin N, S i k) - ∑ k : Fin N, (if k = i then (0 : ℝ) else α / N) := by
      simp only [R, Finset.sum_sub_distrib]
    rw [hsub, h1]; linarith [show (α + c₃) / N = α / N + c₃ / N by ring]
  rw [hsplit]
  calc ‖∑ k : Fin N, (R k : ℂ) * u k - ((α / N : ℝ) : ℂ) * u i‖
      ≤ ‖∑ k : Fin N, (R k : ℂ) * u k‖ + ‖((α / N : ℝ) : ℂ) * u i‖ := norm_sub_le _ _
    _ ≤ (∑ k : Fin N, R k * U) + (α / N) * U := by
        refine add_le_add ?_ ?_
        · calc ‖∑ k : Fin N, (R k : ℂ) * u k‖
              ≤ ∑ k : Fin N, ‖(R k : ℂ) * u k‖ := norm_sum_le _ _
            _ ≤ ∑ k : Fin N, R k * U := Finset.sum_le_sum fun k _ ↦ by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR_nn k)]
                exact mul_le_mul_of_nonneg_left (hU k) (hR_nn k)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hα_pos.le hNpos.le)]
          exact mul_le_mul_of_nonneg_left (hU i) (div_nonneg hα_pos.le hNpos.le)
    _ = ((∑ k : Fin N, R k) + α / N) * U := by rw [← Finset.sum_mul]; ring
    _ ≤ (1 - α + (2 * α + c₃) / N) * U := by
        refine mul_le_mul_of_nonneg_right ?_ hU_nn
        have : (2 * α + c₃) / N = (α + c₃) / N + α / N := by ring
        linarith

/-- **Mean-zero diagonal stability (`‖u‖_∞` bound without `1/√(κ+η)` loss)**:
under `Λ_d ≤ δ₀ := min (c_m / 4) (α * c_m² / 96)` and `(2 * α + 2 * c₃) / N ≤ α / 4`,
every `u i = G i - m_N` satisfies `‖u i‖ ≤ (4 / α) * Upsilon + (8 * c₃ / α) / N`. -/
theorem norm_sub_avg_le_of_schur {N : ℕ} [NeZero N] {z : ℂ} (hz : 0 < z.im)
    {c₁ c₃ c_m : ℝ} (hc₁ : 0 < c₁) (hc₃ : 0 ≤ c₃) (hcm : 0 < c_m)
    (hm_ge : c_m ≤ ‖resolventTransform (semicircleReal 0 1) z‖)
    {S : Fin N → Fin N → ℝ} (hSsym : ∀ i j, S i j = S j i) (hSnn : ∀ i j, 0 ≤ S i j)
    (hSlo : ∀ i j, i ≠ j → c₁ / N ≤ S i j) (hSrow : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    {G Υ : Fin N → ℂ} {Upsilon : ℝ} (hΥ : ∀ i, ‖Υ i‖ ≤ Upsilon)
    (hschur : ∀ i : Fin N, (G i)⁻¹ = -z - ∑ k : Fin N, (S i k : ℂ) * G k + Υ i)
    (hN_large : (2 * min c₁ (1 / 2) + 2 * c₃) / N ≤ min c₁ (1 / 2) / 4)
    (hΛ : ∀ i : Fin N, ‖G i - resolventTransform (semicircleReal 0 1) z‖ ≤
      min (c_m / 4) (min c₁ (1 / 2) * c_m ^ 2 / 96)) :
    let α : ℝ := min c₁ (1 / 2)
    let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, G i
    ∀ i : Fin N, ‖G i - mN‖ ≤ (4 / α) * Upsilon + (8 * c₃ / α) / N := by
  intro α mN
  set m := resolventTransform (semicircleReal 0 1) z
  set δ₀ := min (c_m / 4) (α * c_m ^ 2 / 96)
  have hα_pos : 0 < α := lt_min hc₁ (by norm_num)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hδ₀_cm : δ₀ ≤ c_m / 4 := min_le_left _ _
  have hδ₀_quad : δ₀ ≤ α * c_m ^ 2 / 96 := min_le_right _ _
  have hcm_lt1 : c_m < 1 := lt_of_le_of_lt hm_ge (norm_semicircle_lt_one hz)
  have hm_lt1 : ‖m‖ < 1 := norm_semicircle_lt_one hz
  have hmN_sub : ‖mN - m‖ ≤ δ₀ := by
    have heq : mN - m = (N : ℂ)⁻¹ * ∑ i : Fin N, (G i - m) := by
      simp only [mN, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (G i - m)‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖G i - m‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, δ₀ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hΛ i) (inv_nonneg.mpr hNpos.le)
      _ = δ₀ := by simp [hNpos.ne']
  have hG_lo (i : Fin N) : c_m / 2 ≤ ‖G i‖ := by
    have hrev := norm_sub_norm_le m (G i); rw [norm_sub_rev] at hrev; linarith [hΛ i]
  have hG_hi (i : Fin N) : ‖G i‖ ≤ 2 := by
    have htri := norm_add_le (G i - m) m; simp only [sub_add_cancel] at htri; linarith [hΛ i]
  have hmN_lo : c_m / 2 ≤ ‖mN‖ := by
    have hrev := norm_sub_norm_le m mN; rw [norm_sub_rev] at hrev; linarith
  have hmN_hi : ‖mN‖ ≤ 2 := by
    have htri := norm_add_le (mN - m) m; simp only [sub_add_cancel] at htri; linarith
  have hG_ne (i : Fin N) : G i ≠ 0 := norm_pos_iff.mp (by linarith [hG_lo i])
  have hmN_ne : mN ≠ 0 := norm_pos_iff.mp (by linarith)
  have hfactor (j : Fin N) : ‖(mN * G j - m ^ 2) / (mN * G j)‖ ≤ α / 8 := by
    have hnum : ‖mN * G j - m ^ 2‖ ≤ 3 * δ₀ := by
      rw [show mN * G j - m ^ 2 = (mN - m) * G j + m * (G j - m) by ring]
      calc ‖(mN - m) * G j + m * (G j - m)‖
          ≤ ‖mN - m‖ * ‖G j‖ + ‖m‖ * ‖G j - m‖ := by
            simpa [norm_mul] using norm_add_le ((mN - m) * G j) (m * (G j - m))
        _ ≤ δ₀ * 2 + 1 * δ₀ := add_le_add
            (mul_le_mul hmN_sub (hG_hi j) (norm_nonneg _) (by positivity))
            (mul_le_mul hm_lt1.le (hΛ j) (norm_nonneg _) zero_le_one)
        _ = 3 * δ₀ := by ring
    have hden : c_m ^ 2 / 4 ≤ ‖mN * G j‖ := by
      rw [norm_mul]
      have := mul_le_mul hmN_lo (hG_lo j) (by linarith) (by linarith)
      linarith
    rw [norm_div]
    calc ‖mN * G j - m ^ 2‖ / ‖mN * G j‖
        ≤ (3 * δ₀) / (c_m ^ 2 / 4) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 12 * δ₀ / c_m ^ 2 := by ring
      _ ≤ α / 8 := by rw [div_le_iff₀ (sq_pos_of_pos hcm)]; linarith
  let u : Fin N → ℂ := fun i ↦ G i - mN
  let d : Fin N → ℝ := fun i ↦ ∑ k : Fin N, S i k
  have hsum_u : ∑ k : Fin N, u k = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mN]
    field_simp [hN_ne]; ring
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin N ↦ ‖u i‖)
    Finset.univ_nonempty
  set U : ℝ := ‖u i₀‖
  have hU_le : ∀ k : Fin N, ‖u k‖ ≤ U := fun k ↦ hi₀_max k (Finset.mem_univ k)
  have hU_nn : 0 ≤ U := norm_nonneg _
  have hdiff_eq :
      u i₀ - m ^ 2 * ∑ k : Fin N, (S i₀ k : ℂ) * u k =
        u i₀ * ((mN * G i₀ - m ^ 2) / (mN * G i₀)) -
          (N : ℂ)⁻¹ * ∑ j : Fin N, u j * ((mN * G j - m ^ 2) / (mN * G j)) +
          m ^ 2 * (((d i₀ : ℝ) - (N : ℝ)⁻¹ * ∑ j : Fin N, d j : ℝ) : ℂ) * mN -
          m ^ 2 * ((N : ℂ)⁻¹ * ∑ k : Fin N, ((d k - 1 : ℝ) : ℂ) * u k) -
          m ^ 2 * (Υ i₀ - (N : ℂ)⁻¹ * ∑ j : Fin N, Υ j) := by
    have hinv_diff (j : Fin N) : (G j)⁻¹ - mN⁻¹ = -u j / (mN * G j) :=
      inv_sub_inv_eq hmN_ne (hG_ne j)
    have hschur_u (j : Fin N) :
        (G j)⁻¹ = -z - (d j : ℂ) * mN - ∑ k : Fin N, (S j k : ℂ) * u k + Υ j := by
      rw [hschur j]
      have hGu : ∑ k : Fin N, (S j k : ℂ) * G k =
          (d j : ℂ) * mN + ∑ k : Fin N, (S j k : ℂ) * u k := by
        simp only [d, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by simp only [u]; ring
      rw [hGu]; ring
    have havg_Su : ∑ j : Fin N, ∑ k : Fin N, (S j k : ℂ) * u k =
        ∑ k : Fin N, ((d k - 1 : ℝ) : ℂ) * u k := by
      rw [Finset.sum_comm]
      have h1 : ∑ k : Fin N, ∑ j : Fin N, (S j k : ℂ) * u k =
          ∑ k : Fin N, (d k : ℂ) * u k := Finset.sum_congr rfl fun k _ ↦ by
        rw [← Finset.sum_mul]; congr 1; simp only [d, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun j _ ↦ congrArg Complex.ofReal (hSsym j k)
      rw [h1]
      have hsub : ∑ k : Fin N, ((d k - 1 : ℝ) : ℂ) * u k =
          ∑ k : Fin N, (d k : ℂ) * u k - ∑ k : Fin N, u k := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
      rw [hsub, hsum_u, sub_zero]
    have havg_inv : (N : ℂ)⁻¹ * ∑ j : Fin N, (G j)⁻¹ =
        -z - (((N : ℝ)⁻¹ * ∑ j : Fin N, d j : ℝ) : ℂ) * mN -
          (N : ℂ)⁻¹ * ∑ k : Fin N, ((d k - 1 : ℝ) : ℂ) * u k +
          (N : ℂ)⁻¹ * ∑ j : Fin N, Υ j := by
      simp_rw [hschur_u, Finset.sum_add_distrib, Finset.sum_sub_distrib, havg_Su,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
      push_cast
      have hNinv : (N : ℂ)⁻¹ * (N : ℂ) = 1 := inv_mul_cancel₀ hN_ne
      linear_combination -z * hNinv
    have hdiff_inv : (G i₀)⁻¹ - (N : ℂ)⁻¹ * ∑ j : Fin N, (G j)⁻¹ =
        -u i₀ / (mN * G i₀) + (N : ℂ)⁻¹ * ∑ j : Fin N, u j / (mN * G j) := by
      have h1 : (N : ℂ)⁻¹ * ∑ j : Fin N, ((G j)⁻¹ - mN⁻¹) =
          (N : ℂ)⁻¹ * ∑ j : Fin N, (G j)⁻¹ - mN⁻¹ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
      have h2 : (N : ℂ)⁻¹ * ∑ j : Fin N, ((G j)⁻¹ - mN⁻¹) =
          -((N : ℂ)⁻¹ * ∑ j : Fin N, u j / (mN * G j)) := by
        simp_rw [hinv_diff, neg_div, Finset.sum_neg_distrib, mul_neg]
      have h3 : (N : ℂ)⁻¹ * ∑ j : Fin N, (G j)⁻¹ - mN⁻¹ =
          -((N : ℂ)⁻¹ * ∑ j : Fin N, u j / (mN * G j)) := h1.symm.trans h2
      calc (G i₀)⁻¹ - (N : ℂ)⁻¹ * ∑ j : Fin N, (G j)⁻¹
          = ((G i₀)⁻¹ - mN⁻¹) - ((N : ℂ)⁻¹ * ∑ j : Fin N, (G j)⁻¹ - mN⁻¹) := by ring
        _ = -u i₀ / (mN * G i₀) - -((N : ℂ)⁻¹ * ∑ j : Fin N, u j / (mN * G j)) := by
            rw [hinv_diff i₀, h3]
        _ = -u i₀ / (mN * G i₀) + (N : ℂ)⁻¹ * ∑ j : Fin N, u j / (mN * G j) := by ring
    have hquad_u : m ^ 2 * ((G i₀)⁻¹ - (N : ℂ)⁻¹ * ∑ j : Fin N, (G j)⁻¹) =
        -u i₀ + u i₀ * ((mN * G i₀ - m ^ 2) / (mN * G i₀)) -
          (N : ℂ)⁻¹ * ∑ j : Fin N, u j * ((mN * G j - m ^ 2) / (mN * G j)) := by
      rw [hdiff_inv]
      have hzero_sum : (N : ℂ)⁻¹ * ∑ j : Fin N, u j = 0 := by rw [hsum_u, mul_zero]
      have hsum_rw : m ^ 2 * ((N : ℂ)⁻¹ * ∑ j : Fin N, u j / (mN * G j)) =
          (N : ℂ)⁻¹ * ∑ j : Fin N, u j -
            (N : ℂ)⁻¹ * ∑ j : Fin N, u j * ((mN * G j - m ^ 2) / (mN * G j)) := by
        rw [mul_left_comm, Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hstep (x y w : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
            m ^ 2 * (w / (x * y)) = w - w * ((x * y - m ^ 2) / (x * y)) := by
          field_simp [hx, hy]; ring
        exact hstep mN (G j) (u j) hmN_ne (hG_ne j)
      have hpt0 : m ^ 2 * (-u i₀ / (mN * G i₀)) =
          -u i₀ + u i₀ * ((mN * G i₀ - m ^ 2) / (mN * G i₀)) := by
        have hstep (x y w : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
            m ^ 2 * (-w / (x * y)) = -w + w * ((x * y - m ^ 2) / (x * y)) := by
          field_simp [hx, hy]; ring
        exact hstep mN (G i₀) (u i₀) hmN_ne (hG_ne i₀)
      rw [mul_add, hpt0, hsum_rw, hzero_sum, zero_sub, ← sub_eq_add_neg]
    have hrhs_eq : m ^ 2 * ((G i₀)⁻¹ - (N : ℂ)⁻¹ * ∑ j : Fin N, (G j)⁻¹) =
        -m ^ 2 * (((d i₀ : ℝ) - (N : ℝ)⁻¹ * ∑ j : Fin N, d j : ℝ) : ℂ) * mN -
          m ^ 2 * ∑ k : Fin N, (S i₀ k : ℂ) * u k +
          m ^ 2 * ((N : ℂ)⁻¹ * ∑ k : Fin N, ((d k - 1 : ℝ) : ℂ) * u k) +
          m ^ 2 * (Υ i₀ - (N : ℂ)⁻¹ * ∑ j : Fin N, Υ j) := by
      rw [hschur_u i₀, havg_inv]; push_cast; ring
    have hcomb := hquad_u.symm.trans hrhs_eq
    have hcomb' : -u i₀ + u i₀ * ((mN * G i₀ - m ^ 2) / (mN * G i₀)) -
        (N : ℂ)⁻¹ * ∑ j : Fin N, u j * ((mN * G j - m ^ 2) / (mN * G j)) =
        -(m ^ 2 * (((d i₀ : ℝ) - (N : ℝ)⁻¹ * ∑ j : Fin N, d j : ℝ) : ℂ) * mN) -
          m ^ 2 * ∑ k : Fin N, (S i₀ k : ℂ) * u k +
          m ^ 2 * ((N : ℂ)⁻¹ * ∑ k : Fin N, ((d k - 1 : ℝ) : ℂ) * u k) +
          m ^ 2 * (Υ i₀ - (N : ℂ)⁻¹ * ∑ j : Fin N, Υ j) := by
      simpa only [neg_mul] using hcomb
    exact rearrange_seven hcomb'
  have hlhs_ge : (α - (2 * α + c₃) / N) * U ≤
      ‖u i₀ - m ^ 2 * ∑ k : Fin N, (S i₀ k : ℂ) * u k‖ := by
    have hSu := norm_variance_mulVec_le_of_sum_eq_zero hc₁ hSnn hSlo hSrow hsum_u hU_le i₀
    have hm2 : ‖m ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg m]
    have hmul : ‖m ^ 2 * ∑ k : Fin N, (S i₀ k : ℂ) * u k‖ ≤
        (1 - α + (2 * α + c₃) / N) * U := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hm2 (norm_nonneg _)).trans
        (by rw [one_mul]; exact hSu)
    have hrev := norm_sub_norm_le (u i₀) (m ^ 2 * ∑ k : Fin N, (S i₀ k : ℂ) * u k)
    linarith
  have hrhs_le : ‖u i₀ - m ^ 2 * ∑ k : Fin N, (S i₀ k : ℂ) * u k‖ ≤
      (α / 4 + c₃ / N) * U + 4 * c₃ / N + 2 * Upsilon := by
    rw [hdiff_eq]
    have hm2 : ‖m ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg m]
    have ht1 : ‖u i₀ * ((mN * G i₀ - m ^ 2) / (mN * G i₀))‖ ≤ (α / 8) * U := by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hfactor i₀) hU_nn
    have ht2 : ‖(N : ℂ)⁻¹ * ∑ j : Fin N, u j * ((mN * G j - m ^ 2) / (mN * G j))‖ ≤
        (α / 8) * U := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, u j * ((mN * G j - m ^ 2) / (mN * G j))‖
          ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, (U * (α / 8)) := by
            refine mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
              (inv_nonneg.mpr hNpos.le)
            rw [norm_mul]
            exact mul_le_mul (hU_le j) (hfactor j) (norm_nonneg _) hU_nn
        _ = (α / 8) * U := by simp [hNpos.ne', mul_comm]
    have ht3 : ‖m ^ 2 * (((d i₀ : ℝ) - (N : ℝ)⁻¹ * ∑ j : Fin N, d j : ℝ) : ℂ) * mN‖ ≤
        4 * c₃ / N := by
      have hd_diff : |d i₀ - (N : ℝ)⁻¹ * ∑ j : Fin N, d j| ≤ 2 * c₃ / N := by
        have havg_d : |(N : ℝ)⁻¹ * ∑ j : Fin N, d j - 1| ≤ c₃ / N := by
          have heq : (N : ℝ)⁻¹ * ∑ j : Fin N, d j - 1 = (N : ℝ)⁻¹ * ∑ j : Fin N, (d j - 1) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
          rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
          calc (N : ℝ)⁻¹ * |∑ j : Fin N, (d j - 1)|
              ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, |d j - 1| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
            _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (c₃ / N) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hSrow j)
                  (inv_nonneg.mpr hNpos.le)
            _ = c₃ / N := by simp [hNpos.ne']
        have hdi₀ : |d i₀ - 1| ≤ c₃ / N := hSrow i₀
        have hsub : d i₀ - (N : ℝ)⁻¹ * ∑ j : Fin N, d j =
            (d i₀ - 1) - ((N : ℝ)⁻¹ * ∑ j : Fin N, d j - 1) := by ring
        rw [hsub]
        exact (abs_sub _ _).trans (by linarith [show c₃ / N + c₃ / N = 2 * c₃ / N by ring])
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖m ^ 2‖ * |d i₀ - (N : ℝ)⁻¹ * ∑ j : Fin N, d j| * ‖mN‖
          ≤ 1 * (2 * c₃ / N) * 2 :=
            mul_le_mul (mul_le_mul hm2 hd_diff (abs_nonneg _) zero_le_one) hmN_hi
              (norm_nonneg _) (by positivity)
        _ = 4 * c₃ / N := by ring
    have ht4 : ‖m ^ 2 * ((N : ℂ)⁻¹ * ∑ k : Fin N, ((d k - 1 : ℝ) : ℂ) * u k)‖ ≤
        (c₃ / N) * U := by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum : (N : ℝ)⁻¹ * ‖∑ k : Fin N, ((d k - 1 : ℝ) : ℂ) * u k‖ ≤ (c₃ / N) * U := by
        calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, ((d k - 1 : ℝ) : ℂ) * u k‖
            ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ((c₃ / N) * U) := by
              refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
                (Finset.sum_le_sum fun k _ ↦ ?_)) (inv_nonneg.mpr hNpos.le)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hSrow k) (hU_le k) (norm_nonneg _) (div_nonneg hc₃ hNpos.le)
          _ = (c₃ / N) * U := by simp [hNpos.ne']
      exact (mul_le_mul_of_nonneg_right hm2 (by positivity)).trans (by rw [one_mul]; exact hsum)
    have ht5 : ‖m ^ 2 * (Υ i₀ - (N : ℂ)⁻¹ * ∑ j : Fin N, Υ j)‖ ≤ 2 * Upsilon := by
      have havg_Υ : ‖(N : ℂ)⁻¹ * ∑ j : Fin N, Υ j‖ ≤ Upsilon := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, Υ j‖
            ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, Upsilon :=
              mul_le_mul_of_nonneg_left
                ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hΥ j))
                (inv_nonneg.mpr hNpos.le)
          _ = Upsilon := by simp [hNpos.ne']
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hm2 (norm_nonneg _)).trans
        (by rw [one_mul]; exact (norm_sub_le _ _).trans (by linarith [hΥ i₀]))
    have htri := norm_sub_le
      (u i₀ * ((mN * G i₀ - m ^ 2) / (mN * G i₀)) -
        (N : ℂ)⁻¹ * ∑ j : Fin N, u j * ((mN * G j - m ^ 2) / (mN * G j)) +
        m ^ 2 * (((d i₀ : ℝ) - (N : ℝ)⁻¹ * ∑ j : Fin N, d j : ℝ) : ℂ) * mN -
        m ^ 2 * ((N : ℂ)⁻¹ * ∑ k : Fin N, ((d k - 1 : ℝ) : ℂ) * u k))
      (m ^ 2 * (Υ i₀ - (N : ℂ)⁻¹ * ∑ j : Fin N, Υ j))
    have htri2 := norm_sub_le
      (u i₀ * ((mN * G i₀ - m ^ 2) / (mN * G i₀)) -
        (N : ℂ)⁻¹ * ∑ j : Fin N, u j * ((mN * G j - m ^ 2) / (mN * G j)) +
        m ^ 2 * (((d i₀ : ℝ) - (N : ℝ)⁻¹ * ∑ j : Fin N, d j : ℝ) : ℂ) * mN)
      (m ^ 2 * ((N : ℂ)⁻¹ * ∑ k : Fin N, ((d k - 1 : ℝ) : ℂ) * u k))
    have htri3 := norm_add_le
      (u i₀ * ((mN * G i₀ - m ^ 2) / (mN * G i₀)) -
        (N : ℂ)⁻¹ * ∑ j : Fin N, u j * ((mN * G j - m ^ 2) / (mN * G j)))
      (m ^ 2 * (((d i₀ : ℝ) - (N : ℝ)⁻¹ * ∑ j : Fin N, d j : ℝ) : ℂ) * mN)
    have htri4 := norm_sub_le
      (u i₀ * ((mN * G i₀ - m ^ 2) / (mN * G i₀)))
      ((N : ℂ)⁻¹ * ∑ j : Fin N, u j * ((mN * G j - m ^ 2) / (mN * G j)))
    linarith
  have hcomb : (α / 2) * U ≤ 2 * Upsilon + 4 * c₃ / N := by
    have h1 : (α - (2 * α + 2 * c₃) / N - α / 4) * U ≤ 2 * Upsilon + 4 * c₃ / N := by
      have heq : (2 * α + 2 * c₃) / N = (2 * α + c₃) / N + c₃ / N := by ring
      nlinarith
    have h2 : α / 2 ≤ α - (2 * α + 2 * c₃) / N - α / 4 := by linarith
    exact (mul_le_mul_of_nonneg_right h2 hU_nn).trans h1
  intro i
  have hi : U ≤ (4 / α) * Upsilon + (8 * c₃ / α) / N := by
    have := div_le_div_of_nonneg_right hcomb (show 0 ≤ α / 2 by linarith)
    rw [mul_div_cancel_left₀ U (by linarith)] at this
    calc U ≤ (2 * Upsilon + 4 * c₃ / N) / (α / 2) := this
      _ = (4 / α) * Upsilon + (8 * c₃ / α) / N := by field_simp [hα_pos.ne']; ring
  exact (hU_le i).trans hi

/-- **Large-`η` base bound** requiring NO prior smallness of `Λ_d`:
for `4 ≤ z.im` and `c₃ / N ≤ 1`, `‖G i - m‖ ≤ (2 / z.im²) * Upsilon + (2 * c₃ / z.im³) / N`. -/
theorem norm_sub_semicircle_le_of_large_im {N : ℕ} [NeZero N] {z : ℂ} (hz : 4 ≤ z.im)
    {c₃ : ℝ} (hc₃ : 0 ≤ c₃) (hc₃N : c₃ / N ≤ 1)
    {S : Fin N → Fin N → ℝ} (hSnn : ∀ i j, 0 ≤ S i j)
    (hSrow : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    {G Υ : Fin N → ℂ} (hG_le : ∀ i, ‖G i‖ ≤ z.im⁻¹) (hG_ne : ∀ i, G i ≠ 0)
    {Upsilon : ℝ} (hΥ : ∀ i, ‖Υ i‖ ≤ Upsilon)
    (hschur : ∀ i : Fin N, (G i)⁻¹ = -z - ∑ k : Fin N, (S i k : ℂ) * G k + Υ i) :
    ∀ i : Fin N,
      ‖G i - resolventTransform (semicircleReal 0 1) z‖ ≤
        2 / z.im ^ 2 * Upsilon + 2 * c₃ / z.im ^ 3 / N := by
  have hz_pos : 0 < z.im := by linarith
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz_pos
  have hm_le : ‖m‖ ≤ z.im⁻¹ := norm_semicircle_le_inv_im hz_pos
  have hm_inv : m⁻¹ = -z - m := by
    have hq : m * m + z * m + 1 = 0 := semicircle_quad_eq hz_pos
    field_simp [hm_ne]; linear_combination hq
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin N ↦ ‖G i - m‖)
    Finset.univ_nonempty
  set Λ : ℝ := ‖G i₀ - m‖
  have hΛ_le : ∀ k : Fin N, ‖G k - m‖ ≤ Λ := fun k ↦ hi₀_max k (Finset.mem_univ k)
  have hΛ_nn : 0 ≤ Λ := norm_nonneg _
  have hdiff : G i₀ - m = -G i₀ * m *
      (-(∑ k : Fin N, (S i₀ k : ℂ) * (G k - m)) -
        ((∑ k : Fin N, S i₀ k - 1 : ℝ) : ℂ) * m + Υ i₀) := by
    have h1 : G i₀ - m = -G i₀ * m * ((G i₀)⁻¹ - m⁻¹) := by
      field_simp [hG_ne i₀, hm_ne]; ring
    rw [h1, hschur i₀, hm_inv]
    congr 1
    have hsum : ∑ k : Fin N, (S i₀ k : ℂ) * G k - m =
        ∑ k : Fin N, (S i₀ k : ℂ) * (G k - m) + ((∑ k : Fin N, S i₀ k - 1 : ℝ) : ℂ) * m := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      push_cast; ring
    linear_combination -hsum
  have hrow_hi : ∑ k : Fin N, S i₀ k ≤ 1 + c₃ / N := by linarith [(abs_le.mp (hSrow i₀)).2]
  have hinner : ‖-(∑ k : Fin N, (S i₀ k : ℂ) * (G k - m)) -
      ((∑ k : Fin N, S i₀ k - 1 : ℝ) : ℂ) * m + Υ i₀‖ ≤
      (1 + c₃ / N) * Λ + (c₃ / N) * z.im⁻¹ + Upsilon := by
    have hS : ‖∑ k : Fin N, (S i₀ k : ℂ) * (G k - m)‖ ≤ (1 + c₃ / N) * Λ := by
      calc ‖∑ k : Fin N, (S i₀ k : ℂ) * (G k - m)‖
          ≤ ∑ k : Fin N, S i₀ k * Λ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hSnn i₀ k)]
            exact mul_le_mul_of_nonneg_left (hΛ_le k) (hSnn i₀ k))
        _ = (∑ k : Fin N, S i₀ k) * Λ := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 + c₃ / N) * Λ := mul_le_mul_of_nonneg_right hrow_hi hΛ_nn
    have hd : ‖((∑ k : Fin N, S i₀ k - 1 : ℝ) : ℂ) * m‖ ≤ (c₃ / N) * z.im⁻¹ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hSrow i₀) hm_le (norm_nonneg _) (div_nonneg hc₃ (Nat.cast_nonneg N))
    have htri := norm_add_le
      (-(∑ k : Fin N, (S i₀ k : ℂ) * (G k - m)) - ((∑ k : Fin N, S i₀ k - 1 : ℝ) : ℂ) * m) (Υ i₀)
    have htri2 := norm_sub_le
      (-(∑ k : Fin N, (S i₀ k : ℂ) * (G k - m))) (((∑ k : Fin N, S i₀ k - 1 : ℝ) : ℂ) * m)
    rw [norm_neg] at htri2
    linarith [hΥ i₀]
  have hprod_le : ‖-G i₀ * m‖ ≤ (z.im ^ 2)⁻¹ := by
    rw [norm_mul, norm_neg, sq, mul_inv]
    exact mul_le_mul (hG_le i₀) hm_le (norm_nonneg _) (inv_nonneg.mpr hz_pos.le)
  have hΛ_step : Λ ≤ (z.im ^ 2)⁻¹ * ((1 + c₃ / N) * Λ + (c₃ / N) * z.im⁻¹ + Upsilon) := by
    calc Λ = ‖-G i₀ * m * (-(∑ k : Fin N, (S i₀ k : ℂ) * (G k - m)) -
            ((∑ k : Fin N, S i₀ k - 1 : ℝ) : ℂ) * m + Υ i₀)‖ := congrArg norm hdiff
      _ = ‖-G i₀ * m‖ * ‖-(∑ k : Fin N, (S i₀ k : ℂ) * (G k - m)) -
            ((∑ k : Fin N, S i₀ k - 1 : ℝ) : ℂ) * m + Υ i₀‖ := norm_mul _ _
      _ ≤ (z.im ^ 2)⁻¹ * ((1 + c₃ / N) * Λ + (c₃ / N) * z.im⁻¹ + Upsilon) :=
          mul_le_mul hprod_le hinner (norm_nonneg _) (by positivity)
  have hcontr : (z.im ^ 2)⁻¹ * (1 + c₃ / N) ≤ 1 / 2 := by
    have hzsq : (16 : ℝ) ≤ z.im ^ 2 := by nlinarith
    have hinv : (z.im ^ 2)⁻¹ ≤ 1 / 16 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    have h12 : 1 + c₃ / N ≤ 2 := by linarith
    have hinv_nn : 0 ≤ (z.im ^ 2)⁻¹ := by positivity
    nlinarith
  have hhalf : (1 / 2) * Λ ≤ (z.im ^ 2)⁻¹ * Upsilon + (z.im ^ 3)⁻¹ * (c₃ / N) := by
    have hpow3 : (z.im ^ 2)⁻¹ * ((c₃ / N) * z.im⁻¹) = (z.im ^ 3)⁻¹ * (c₃ / N) := by
      rw [pow_succ, mul_inv]; ring
    nlinarith [mul_le_mul_of_nonneg_right hcontr hΛ_nn]
  intro i
  have hfin : Λ ≤ 2 / z.im ^ 2 * Upsilon + 2 * c₃ / z.im ^ 3 / N := by
    calc Λ ≤ 2 * ((z.im ^ 2)⁻¹ * Upsilon + (z.im ^ 3)⁻¹ * (c₃ / N)) := by linarith
      _ = 2 / z.im ^ 2 * Upsilon + 2 * c₃ / z.im ^ 3 / N := by ring
  exact (hΛ_le i).trans hfin

/-- **Deterministic Vertical-Grid Continuity Dichotomy**: propagates smallness `Λ_d ≤ δ₀` and the
two-regime semicircle stability bound down any descending vertical grid `η 0 ≥ η 1 ≥ ... ≥ η K`. -/
theorem vertical_grid_continuity_dichotomy {K : ℕ} {E δ₀ Δ : ℝ}
    {η r ρ Λ_d U_inf : Fin (K + 1) → ℝ} {mN : Fin (K + 1) → ℂ}
    (hη_pos : ∀ k, 0 < η k)
    (hη_anti : ∀ k : Fin K, η k.succ ≤ η k.castSucc)
    (hr_pos : ∀ k, 0 < r k)
    (hr_mono : ∀ k : Fin K, r k.castSucc ≤ r k.succ)
    (hΔ_le : ∀ k, Δ ≤ Real.sqrt (r k))
    (hsmall : ∀ k, 6 * Real.sqrt (r k) + ρ k ≤ δ₀)
    (hΛ_le_sum : ∀ k, Λ_d k ≤ U_inf k +
      ‖mN k - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η k : ℂ) * I)‖)
    (hlip_Λ : ∀ k : Fin K, Λ_d k.succ ≤ Λ_d k.castSucc + Δ)
    (hlip_mN : ∀ k : Fin K,
      ‖mN k.succ - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η k.succ : ℂ) * I)‖ ≤
        ‖mN k.castSucc -
          resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η k.castSucc : ℂ) * I)‖ + Δ)
    (himp : ∀ k, Λ_d k ≤ δ₀ →
      U_inf k ≤ ρ k ∧
        ‖semicircleResidual 0 1 ((E : ℂ) + (η k : ℂ) * I) (mN k)‖ ≤ r k)
    (hbase_Λ : Λ_d 0 ≤ δ₀)
    (hbase_mN : ‖mN 0 - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η 0 : ℂ) * I)‖ ≤
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η 0 : ℂ) * I)‖ / 2) :
    ∀ k : Fin (K + 1),
      let z : ℂ := (E : ℂ) + (η k : ℂ) * I
      let b : ℝ := ‖semicircleStabilityDenom 0 1 z‖
      let d : ℝ := ‖mN k - resolventTransform (semicircleReal 0 1) z‖
      Λ_d k ≤ δ₀ ∧ U_inf k ≤ ρ k ∧
        (4 * Real.sqrt (r k) ≤ b → d ≤ 2 * r k / b) ∧
        (b < 4 * Real.sqrt (r k) → d ≤ 5 * Real.sqrt (r k)) ∧
        d ≤ 5 * Real.sqrt (r k) := by
  have hstep_small {k : Fin (K + 1)}
      (hres : ‖semicircleResidual 0 1 ((E : ℂ) + (η k : ℂ) * I) (mN k)‖ ≤ r k)
      (hb : ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η k : ℂ) * I)‖ < 4 * Real.sqrt (r k)) :
      ‖mN k - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η k : ℂ) * I)‖ ≤
        5 * Real.sqrt (r k) := by
    by_contra hgt
    push Not at hgt
    set z : ℂ := (E : ℂ) + (η k : ℂ) * I
    have hz : 0 < z.im := by simpa [z] using hη_pos k
    set d := ‖mN k - resolventTransform (semicircleReal 0 1) z‖
    set b := ‖semicircleStabilityDenom 0 1 z‖
    have hrev : d - b ≤ ‖semicircleStabilityDenom 0 1 z +
        ((1 : ℝ≥0) : ℂ) * (mN k - resolventTransform (semicircleReal 0 1) z)‖ := by
      have h := norm_sub_norm_le (mN k - resolventTransform (semicircleReal 0 1) z)
        (-semicircleStabilityDenom 0 1 z)
      simpa [sub_neg_eq_add, add_comm, norm_neg] using h
    have hfac := congrArg norm (semicircleResidual_eq_sub_mul (a := 0) (v := 1) hz (mN k))
    rw [norm_mul] at hfac
    have hsq : Real.sqrt (r k) * Real.sqrt (r k) = r k := Real.mul_self_sqrt (hr_pos k).le
    have hprod : 5 * r k < d * ‖semicircleStabilityDenom 0 1 z +
        ((1 : ℝ≥0) : ℂ) * (mN k - resolventTransform (semicircleReal 0 1) z)‖ := by
      have h1 : Real.sqrt (r k) < d - b := by linarith
      have h2 : 5 * Real.sqrt (r k) * Real.sqrt (r k) < d * (d - b) :=
        mul_lt_mul'' hgt h1 (by positivity) (by positivity)
      have h3 : d * (d - b) ≤ d * ‖semicircleStabilityDenom 0 1 z +
          ((1 : ℝ≥0) : ℂ) * (mN k - resolventTransform (semicircleReal 0 1) z)‖ :=
        mul_le_mul_of_nonneg_left hrev (norm_nonneg _)
      nlinarith
    linarith [hr_pos k]
  have hfive {r₀ b₀ d₀ : ℝ} (hr₀ : 0 < r₀)
      (h1 : 4 * Real.sqrt r₀ ≤ b₀ → d₀ ≤ 2 * r₀ / b₀)
      (h2 : b₀ < 4 * Real.sqrt r₀ → d₀ ≤ 5 * Real.sqrt r₀) : d₀ ≤ 5 * Real.sqrt r₀ := by
    by_cases hb : 4 * Real.sqrt r₀ ≤ b₀
    · have hdiv : 2 * r₀ / b₀ ≤ Real.sqrt r₀ / 2 := by
        have hbpos : 0 < b₀ := lt_of_lt_of_le (by positivity) hb
        rw [div_le_div_iff₀ hbpos two_pos]
        have hsq : Real.sqrt r₀ * Real.sqrt r₀ = r₀ := Real.mul_self_sqrt hr₀.le
        nlinarith [Real.sqrt_pos.mpr hr₀]
      exact (h1 hb).trans (by linarith [Real.sqrt_nonneg r₀])
    · exact h2 (lt_of_not_ge hb)
  have hmain : ∀ m : ℕ, ∀ hm : m < K + 1,
      let k : Fin (K + 1) := ⟨m, hm⟩
      let z : ℂ := (E : ℂ) + (η k : ℂ) * I
      let b : ℝ := ‖semicircleStabilityDenom 0 1 z‖
      let d : ℝ := ‖mN k - resolventTransform (semicircleReal 0 1) z‖
      Λ_d k ≤ δ₀ ∧ U_inf k ≤ ρ k ∧
        (4 * Real.sqrt (r k) ≤ b → d ≤ 2 * r k / b) ∧
        (b < 4 * Real.sqrt (r k) → d ≤ 5 * Real.sqrt (r k)) ∧
        d ≤ 5 * Real.sqrt (r k) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0eq : (⟨0, hm⟩ : Fin (K + 1)) = 0 := Fin.ext rfl
      rw [h0eq]
      obtain ⟨hU0, hres0⟩ := himp 0 hbase_Λ
      have hbig : 4 * Real.sqrt (r 0) ≤
          ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η 0 : ℂ) * I)‖ →
          ‖mN 0 - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η 0 : ℂ) * I)‖ ≤
            2 * r 0 / ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η 0 : ℂ) * I)‖ := fun _ ↦ by
        have hz0 : 0 < ((E : ℂ) + (η 0 : ℂ) * I).im := by simpa using hη_pos 0
        have hst := norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1) hz0
          (by simpa using hbase_mN)
        exact hst.trans (div_le_div_of_nonneg_right (by linarith) (norm_nonneg _))
      have hsm : ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η 0 : ℂ) * I)‖ < 4 * Real.sqrt (r 0) →
          ‖mN 0 - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η 0 : ℂ) * I)‖ ≤
            5 * Real.sqrt (r 0) := hstep_small hres0
      exact ⟨hbase_Λ, hU0, hbig, hsm, hfive (hr_pos 0) hbig hsm⟩
    | succ m ih =>
      intro hm
      have hmK : m < K := by omega
      let j : Fin K := ⟨m, hmK⟩
      have hj_cast : j.castSucc = ⟨m, by omega⟩ := rfl
      have hj_succ : j.succ = ⟨m + 1, hm⟩ := rfl
      obtain ⟨_, ihU, ihBig, _, ihFive⟩ := ih (by omega)
      rw [← hj_cast] at ihU ihBig ihFive
      have hΛ_succ : Λ_d j.succ ≤ δ₀ := by
        have hΛ_prev := hΛ_le_sum j.castSucc
        have hlip := hlip_Λ j
        have hΔ := hΔ_le j.castSucc
        have hsm := hsmall j.castSucc
        linarith
      obtain ⟨hU_succ, hres_succ⟩ := himp j.succ hΛ_succ
      have hbig : 4 * Real.sqrt (r j.succ) ≤
          ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η j.succ : ℂ) * I)‖ →
          ‖mN j.succ - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η j.succ : ℂ) * I)‖ ≤
            2 * r j.succ / ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η j.succ : ℂ) * I)‖ := by
        intro hb_succ
        have hb_mono := norm_stabilityDenom_mono_im E (hη_pos j.succ) (hη_anti j)
        have hr_le : Real.sqrt (r j.castSucc) ≤ Real.sqrt (r j.succ) :=
          Real.sqrt_le_sqrt (hr_mono j)
        have hb_prev : 4 * Real.sqrt (r j.castSucc) ≤
            ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η j.castSucc : ℂ) * I)‖ := by linarith
        have hprev_d := ihBig hb_prev
        have hprev_le : 2 * r j.castSucc /
            ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η j.castSucc : ℂ) * I)‖ ≤
            Real.sqrt (r j.castSucc) / 2 := by
          have hr_cpos : 0 < r j.castSucc := hr_pos j.castSucc
          have hbpos : 0 < ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η j.castSucc : ℂ) * I)‖ :=
            lt_of_lt_of_le (by positivity) hb_prev
          rw [div_le_div_iff₀ hbpos two_pos]
          have hsq : Real.sqrt (r j.castSucc) * Real.sqrt (r j.castSucc) = r j.castSucc :=
            Real.mul_self_sqrt hr_cpos.le
          nlinarith [Real.sqrt_pos.mpr hr_cpos]
        have hhalf : ‖mN j.succ -
            resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η j.succ : ℂ) * I)‖ ≤
            ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η j.succ : ℂ) * I)‖ / 2 := by
          linarith [hlip_mN j, hΔ_le j.succ]
        have hzs : 0 < ((E : ℂ) + (η j.succ : ℂ) * I).im := by simpa using hη_pos j.succ
        have hst := norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1) hzs
          (by simpa using hhalf)
        exact hst.trans (div_le_div_of_nonneg_right (by linarith) (norm_nonneg _))
      have hsm := hstep_small hres_succ
      rw [← hj_succ]
      exact ⟨hΛ_succ, hU_succ, hbig, hsm, hfive (hr_pos j.succ) hbig hsm⟩
  intro k
  exact hmain k.val k.isLt

/-- **Optimal averaged-law algebra lemma**: whenever `r = M * localScale N z ^ 2` (`1 ≤ M`),
both branches of the continuity dichotomy imply `d ≤ 20 * M / (N * z.im)`. -/
theorem averaged_bound_of_dichotomy {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im)
    {M d : ℝ} (hM : 1 ≤ M)
    (hbig : 4 * Real.sqrt (M * localScale N z ^ 2) ≤ ‖semicircleStabilityDenom 0 1 z‖ →
      d ≤ 2 * (M * localScale N z ^ 2) / ‖semicircleStabilityDenom 0 1 z‖)
    (hsmall : ‖semicircleStabilityDenom 0 1 z‖ < 4 * Real.sqrt (M * localScale N z ^ 2) →
      d ≤ 5 * Real.sqrt (M * localScale N z ^ 2)) :
    d ≤ 20 * M / ((N : ℝ) * z.im) := by
  set Ψ := localScale N z
  set b := ‖semicircleStabilityDenom 0 1 z‖
  set Nη := (N : ℝ) * z.im
  have hNη : 0 < Nη := mul_pos (Nat.cast_pos.mpr hN) hz
  have hΨ_pos : 0 < Ψ := localScale_pos hN hz
  have hM_pos : 0 < M := by linarith
  have hsqrt_eq : Real.sqrt (M * Ψ ^ 2) = Real.sqrt M * Ψ := by
    rw [Real.sqrt_mul hM_pos.le, Real.sqrt_sq hΨ_pos.le]
  have him_le : 2 * (resolventTransform (semicircleReal 0 1) z).im ≤ b :=
    two_mul_im_semicircle_le_stabilityDenom hz
  have him_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
  have hinv_le_Ψ : Nη⁻¹ ≤ Ψ := by
    change Nη⁻¹ ≤ localScale N z
    rw [localScale_def]
    linarith [Real.sqrt_nonneg ((resolventTransform (semicircleReal 0 1) z).im / Nη)]
  by_cases hb : 4 * Real.sqrt (M * Ψ ^ 2) ≤ b
  · have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb
    have hΨ_sq : Ψ ^ 2 ≤ 2 * ((resolventTransform (semicircleReal 0 1) z).im / Nη + Nη⁻¹ ^ 2) := by
      have h1 : Ψ = Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / Nη) + Nη⁻¹ := rfl
      rw [h1]
      have hsq : Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / Nη) ^ 2 =
          (resolventTransform (semicircleReal 0 1) z).im / Nη :=
        Real.sq_sqrt (div_nonneg him_nn hNη.le)
      nlinarith [sq_nonneg (Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / Nη) - Nη⁻¹)]
    have hb_ge_Nη : 4 * Nη⁻¹ ≤ b := by
      rw [hsqrt_eq] at hb
      have h1 : (1 : ℝ) ≤ Real.sqrt M := by rw [Real.one_le_sqrt]; exact hM
      nlinarith
    have hpart1 : 4 * M * ((resolventTransform (semicircleReal 0 1) z).im / Nη) / b ≤
        2 * M / Nη := by
      rw [div_le_div_iff₀ hb_pos hNη]
      have heq : 4 * M * ((resolventTransform (semicircleReal 0 1) z).im / Nη) * Nη =
          4 * M * (resolventTransform (semicircleReal 0 1) z).im := by field_simp [hNη.ne']
      rw [heq]; nlinarith
    have hpart2 : 4 * M * Nη⁻¹ ^ 2 / b ≤ M / Nη := by
      rw [div_le_div_iff₀ hb_pos hNη]
      have heq : 4 * M * Nη⁻¹ ^ 2 * Nη = 4 * M * Nη⁻¹ := by field_simp [hNη.ne']
      rw [heq]; nlinarith
    calc d ≤ 2 * (M * Ψ ^ 2) / b := hbig hb
      _ ≤ 2 * (M * (2 * ((resolventTransform (semicircleReal 0 1) z).im / Nη + Nη⁻¹ ^ 2))) / b :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hΨ_sq hM_pos.le) zero_le_two) hb_pos.le
      _ = 4 * M * ((resolventTransform (semicircleReal 0 1) z).im / Nη) / b +
            4 * M * Nη⁻¹ ^ 2 / b := by ring
      _ ≤ 2 * M / Nη + M / Nη := add_le_add hpart1 hpart2
      _ ≤ 20 * M / Nη := by
          have : 0 ≤ M / Nη := div_nonneg hM_pos.le hNη.le
          linarith [show 2 * M / Nη + M / Nη = 3 * (M / Nη) by ring,
            show 20 * M / Nη = 20 * (M / Nη) by ring]
  · push Not at hb
    rw [hsqrt_eq] at hb
    have him_lt : (resolventTransform (semicircleReal 0 1) z).im ≤ 2 * Real.sqrt M * Ψ := by
      linarith
    have hsqrt_le : Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / Nη) ≤
        Ψ / 2 + Real.sqrt M / Nη := by
      have h1 : (resolventTransform (semicircleReal 0 1) z).im / Nη ≤
          (2 * Real.sqrt M * Ψ) / Nη := div_le_div_of_nonneg_right him_lt hNη.le
      have h2 : (2 * Real.sqrt M * Ψ) / Nη ≤ (Ψ / 2 + Real.sqrt M / Nη) ^ 2 := by
        have hdiff : (Ψ / 2 + Real.sqrt M / Nη) ^ 2 - (2 * Real.sqrt M * Ψ) / Nη =
            (Ψ / 2 - Real.sqrt M / Nη) ^ 2 := by ring
        linarith [sq_nonneg (Ψ / 2 - Real.sqrt M / Nη)]
      exact (Real.sqrt_le_iff).mpr ⟨by positivity, h1.trans h2⟩
    have hΨ_le : Ψ ≤ 4 * Real.sqrt M / Nη := by
      have hdef : Ψ = Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / Nη) + Nη⁻¹ := rfl
      have h1 : (1 : ℝ) ≤ Real.sqrt M := by rw [Real.one_le_sqrt]; exact hM
      have hinv : Nη⁻¹ ≤ Real.sqrt M / Nη := by
        rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right h1 hNη.le
      have h4 : 4 * Real.sqrt M / Nη = 4 * (Real.sqrt M / Nη) := by ring
      linarith
    calc d ≤ 5 * Real.sqrt (M * Ψ ^ 2) := hsmall (by rwa [hsqrt_eq])
      _ = 5 * Real.sqrt M * Ψ := by rw [hsqrt_eq]; ring
      _ ≤ 5 * Real.sqrt M * (4 * Real.sqrt M / Nη) :=
          mul_le_mul_of_nonneg_left hΨ_le (by positivity)
      _ = 20 * (Real.sqrt M * Real.sqrt M) / Nη := by ring
      _ = 20 * M / Nη := by rw [Real.mul_self_sqrt hM_pos.le]

end SelfConsistentStability

end ProbabilityTheory
end
