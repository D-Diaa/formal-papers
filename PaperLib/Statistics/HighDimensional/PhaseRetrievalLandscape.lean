module

public import PaperLib.Statistics.HighDimensional.PhaseRetrievalNets

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Global Benign Landscape of Non-Convex Phase Retrieval Outside the Local Ball

Unconditional high-probability proof under standard Lean axioms of the Sun–Qu–Wright global
landscape geometry for `phaseQuarticLoss` outside the local ball `phaseDist x x_s ≤ 1 / 8`,
building on `PaperLib.Statistics.HighDimensional.PhaseRetrievalNets`:

## Main results

* `PaperLib.Optimization.re_inner_linearComb_phaseQuarticGrad_lower_bound`: uniform directional
  gradient lower bound over `‖x‖ ≤ R` at `m ≥ C n (log n)³`.
* `PaperLib.Optimization.radial_grad_pos_of_large_norm`: strict radial gradient positivity for
  `‖x‖ > 21 / 20` at `m ≥ C n log n`.
* `PaperLib.Optimization.benign_landscape_outside_local_ball`: spanning measurements and every
  second-order critical point lies in `phaseDist x x_s ≤ 1 / 8` at `m ≥ C n (log n)³`.

## References

* Ju Sun, Qing Qu, and John Wright, *A geometric analysis of phase retrieval*, Found. Comput.
  Math. 18 (2018), no. 5, 1131–1198.
-/

public section

open MeasureTheory Optimization ProbabilityTheory Filter TauCeti.Probability
open scoped Real InnerProductSpace BigOperators

namespace PaperLib.Optimization

/-! ### 1. Elementary Log, Measure, Moment, and Cutoff-Tail Utilities -/

private lemma half_lt_log_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) < Real.log n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [Real.lt_log_iff_exp_lt (by linarith)]; exact h1.trans_le hn2

private lemma five_lt_log_of_243_le {m : ℕ} (hm : 243 ≤ m) : (5 : ℝ) < Real.log m := by
  have hm' : (243 : ℝ) ≤ m := by exact_mod_cast hm
  have hexp5 : Real.exp 5 < 243 := ((by rw [← Real.exp_nat_mul]; norm_num :
    Real.exp 5 = Real.exp 1 ^ 5).trans_lt (pow_lt_pow_left₀
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3)
      (Real.exp_pos 1).le (by norm_num))).trans_eq (by norm_num)
  rw [Real.lt_log_iff_exp_lt (by linarith)]; exact hexp5.trans_le hm'

private lemma exp_neg_mul_le_div {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-c * (m : ℝ)) ≤ 1 / (c * (m : ℝ)) := by
  rw [neg_mul, Real.exp_neg, one_div]; exact inv_anti₀ (mul_pos hc (Nat.cast_pos.mpr hm))
    (by linarith [Real.add_one_le_exp (c * (m : ℝ))])

private lemma div_sq_le_div {c : ℝ} (hc : 0 ≤ c) {m : ℕ} (hm : 1 ≤ m) :
    c / (m : ℝ) ^ 2 ≤ c / (m : ℝ) :=
  div_le_div_of_nonneg_left hc (by positivity) (by nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hm])

private lemma four_exp_add_three_div_sq_le {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    4 * Real.exp (-c * (m : ℝ)) + 3 / (m : ℝ) ^ 2 ≤ (4 / c + 3) / (m : ℝ) := by
  have h1 : 4 * Real.exp (-c * (m : ℝ)) ≤ (4 / c) / (m : ℝ) :=
    (mul_le_mul_of_nonneg_left (exp_neg_mul_le_div hc hm) (by norm_num)).trans_eq (by ring)
  linarith [div_sq_le_div (c := 3) (by norm_num) hm,
    show (4 / c) / (m : ℝ) + 3 / (m : ℝ) = (4 / c + 3) / (m : ℝ) by ring]

private lemma scale_nlog3_to_nlog {C : ℝ} {n m : ℕ} (hC : 0 ≤ C) (hn : 2 ≤ n)
    (h : 4 * C * (n : ℝ) * (Real.log n) ^ 3 ≤ (m : ℝ)) :
    C * (n : ℝ) * Real.log n ≤ (m : ℝ) := by
  have hlogn := half_lt_log_of_two_le hn
  have hle : Real.log n ≤ 4 * (Real.log n) ^ 3 := by
    nlinarith only [hlogn, (by nlinarith only [hlogn] : (1 / 4 : ℝ) ≤ (Real.log n) ^ 2)]
  linarith only [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ C * (n : ℝ)), h]

private lemma measureReal_univ_sub_le_of_union {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {A B : Set α} {p : ℝ}
    (hcover : ∀ w, w ∈ A ∨ w ∈ B) (hB : P.real B ≤ p) : 1 - p ≤ P.real A := by
  have h1 : (1 : ℝ) ≤ P.real A + P.real B := probReal_univ.symm.trans_le
    ((measureReal_mono (fun w _ ↦ hcover w) (measure_ne_top P _)).trans (measureReal_union_le A B))
  linarith

private lemma measureReal_compl_le_of_isClosed {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {E : Set α} {p : ℝ} (hclosed : IsClosed E) (hE : 1 - p ≤ P.real E) :
    P.real Eᶜ ≤ p := by rw [probReal_compl_eq_one_sub hclosed.measurableSet]; linarith

private lemma isClosed_uniform_subexp_event {n m : ℕ} {R ε : ℝ}
    (G : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ) (hG : ∀ x, Continuous (G x)) :
    IsClosed {w : Fin m → Fin n → ℂ | ∀ x ∈ (⊤ : Submodule ℝ _), ‖x‖ ≤ R →
      |(1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) -
        ∫ z, G x z ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1| ≤ ε} := by
  simpa only [Set.ofPred_forall] using isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_le (by have := hG x; fun_prop) continuous_const

private lemma isClosed_spectralInit_event {n m : ℕ} (x_s : EuclideanSpace ℂ (Fin n)) (δ : ℝ) :
    IsClosed {w : Fin m → Fin n → ℂ | ∀ y : EuclideanSpace ℂ (Fin n),
      |(1 / (m : ℝ)) * ∑ k : Fin m,
          ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 (w k), y⟫_ℂ‖ ^ 2 -
        (‖y‖ ^ 2 + ‖⟪x_s, y⟫_ℂ‖ ^ 2)| ≤ δ * ‖y‖ ^ 2} := by
  simpa only [Set.ofPred_forall] using isClosed_iInter fun y ↦
    isClosed_le (by fun_prop) continuous_const

private lemma continuous_phaseCutoff_inner {n : ℕ} (M : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    Continuous (fun z : Fin n → ℂ ↦ phaseCutoff M (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2)) := by
  have h1 : Continuous (phaseCutoff M) := by
    rw [show phaseCutoff M = fun r ↦ max 0 (min 1 (2 - r / M ^ 2)) from funext (phaseCutoff_def M)]
    fun_prop
  have h2 : Continuous (fun z : Fin n → ℂ ↦ ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2) := by fun_prop
  exact h1.comp h2

private lemma trunc_compl_le_inv_m {n m : ℕ} (hm : 243 ≤ m)
    {x_s : EuclideanSpace ℂ (Fin n)} (hxs : ‖x_s‖ = 1) :
    (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
      {w : Fin m → Fin n → ℂ | ∀ r : Fin m, ‖⟪x_s, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤
        max ((((1 : ℕ) : ℝ) + 1) * Real.log m) 10}ᶜ ≤ 1 / (m : ℝ) := by
  have hlogm5 := five_lt_log_of_243_le hm; have hm_pos : (0 : ℝ) < m := by positivity
  refine (measureReal_exists_norm_inner_sq_gt_le hxs (by positivity)).trans_eq ?_
  rw [show max ((((1 : ℕ) : ℝ) + 1) * Real.log m) 10 = 2 * Real.log m by
      rw [show (((1 : ℕ) : ℝ) + 1) = 2 by norm_num, max_eq_left (by linarith)],
    show -(2 * Real.log m) = ((2 : ℕ) : ℝ) * (-Real.log m) by norm_num,
    Real.exp_nat_mul, Real.exp_neg, Real.exp_log hm_pos]; field_simp [hm_pos.ne']

private lemma abs_re_star_mul_le (a b : ℂ) : |(star a * b).re| ≤ ‖a‖ * ‖b‖ :=
  (Complex.abs_re_le_norm (star a * b)).trans_eq (by rw [norm_mul, norm_star])

private lemma integrable_and_integral_re_four_inner {n : ℕ}
    (u₀ u₁ u₂ u₃ : EuclideanSpace ℂ (Fin n)) :
    Integrable (fun z : Fin n → ℂ ↦ (⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₁, WithLp.toLp 2 z⟫_ℂ *
        ⟪u₂, WithLp.toLp 2 z⟫_ℂ * star ⟪u₃, WithLp.toLp 2 z⟫_ℂ).re)
      (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) ∧
    ∫ z : Fin n → ℂ, (⟪u₀, WithLp.toLp 2 z⟫_ℂ * star ⟪u₁, WithLp.toLp 2 z⟫_ℂ *
        ⟪u₂, WithLp.toLp 2 z⟫_ℂ * star ⟪u₃, WithLp.toLp 2 z⟫_ℂ).re
      ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 =
      (⟪u₀, u₁⟫_ℂ * ⟪u₂, u₃⟫_ℂ + ⟪u₀, u₃⟫_ℂ * ⟪u₂, u₁⟫_ℂ).re := by
  have h := four_inner_properComplexGaussianMeasure u₀ u₁ u₂ u₃
  exact ⟨by simpa only [RCLike.re_eq_complex_re] using h.1.re,
    by simpa only [RCLike.re_eq_complex_re, h.2] using integral_re h.1⟩

private lemma integral_one_sub_phaseCutoff_mul_le {n : ℕ} {M R B₂ : ℝ}
    (hM : 0 < M) (_hR : 0 < R) (hB₂ : 0 ≤ B₂) {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ ≤ R)
    {h : (Fin n → ℂ) → ℝ} (hh_nn : ∀ z, 0 ≤ h z) (hh_zero : x = 0 → ∀ z, h z = 0)
    (hh_int : Integrable h (properComplexGaussianMeasure (0 : Fin n → ℂ) 1))
    (hh_sq_int : Integrable (fun z ↦ (h z) ^ 2) (properComplexGaussianMeasure (0 : Fin n → ℂ) 1))
    (hh_sq_le : ∫ z, (h z) ^ 2 ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 ≤ B₂) :
    ∫ z, (1 - phaseCutoff M (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2)) * h z
        ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 ≤
      ((1 + B₂) / 2) * Real.exp (-(M ^ 2) / (2 * R ^ 2)) := by
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  by_cases hx0 : x = 0
  · simp_rw [hh_zero hx0, mul_zero, integral_zero]; positivity
  · have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : EuclideanSpace ℂ (Fin n) := (‖x‖⁻¹ : ℝ) • x
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn_pos.le),
        inv_mul_cancel₀ hxn_pos.ne']
    let S : Set (Fin n → ℂ) := {z | M ^ 2 < ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2}
    have hS_meas : MeasurableSet S := (isOpen_lt continuous_const (by fun_prop)).measurableSet
    have hS_eq : S = {z | M ^ 2 / ‖x‖ ^ 2 < ‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2} := by
      ext z
      simp only [S, Set.mem_ofPred_eq, u, norm_inner_symm (WithLp.toLp 2 z) x]
      have hsc : ‖⟪(‖x‖⁻¹ : ℝ) • x, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 =
          ‖⟪x, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 / ‖x‖ ^ 2 := by
        rw [inner_smul_left_eq_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn_pos.le),
          mul_pow, inv_pow, inv_mul_eq_div]
      rw [hsc, div_lt_div_iff_of_pos_right (sq_pos_of_pos hxn_pos)]
    have hS_prob : μ.real S ≤ Real.exp (-(M ^ 2) / R ^ 2) := by
      rw [hS_eq, measureReal_norm_inner_sq_gt hu (by positivity), neg_div]
      exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg M)
        (sq_pos_of_pos hxn_pos) (pow_le_pow_left₀ hxn_pos.le hx 2)))
    let t : ℝ := Real.exp (-(M ^ 2) / (2 * R ^ 2))
    have ht_pos : 0 < t := Real.exp_pos _
    have hcut_cont : Continuous (fun z : Fin n → ℂ ↦
        1 - phaseCutoff M (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2)) :=
      continuous_const.sub (continuous_phaseCutoff_inner M x)
    have hlhs_int : Integrable (fun z ↦
        (1 - phaseCutoff M (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2)) * h z) μ := by
      refine hh_int.bdd_mul (c := 1) hcut_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ ?_)
      have hle1 := phaseCutoff_le_one M (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2)
      have hge0 := phaseCutoff_nonneg M (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    have hind_int : Integrable (S.indicator (1 : (Fin n → ℂ) → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hS_meas
    have hpt (z : Fin n → ℂ) : (1 - phaseCutoff M (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2)) * h z ≤
        (1 / (2 * t)) * S.indicator (1 : (Fin n → ℂ) → ℝ) z + (t / 2) * (h z) ^ 2 := by
      by_cases hzS : z ∈ S
      · rw [Set.indicator_of_mem hzS, Pi.one_apply]
        have hge0 := phaseCutoff_nonneg M (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2)
        have h1 : (1 - phaseCutoff M (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2)) * h z ≤ h z :=
          mul_le_of_le_one_left (hh_nn z) (by linarith)
        have hdiv := (le_div_iff₀' (by positivity : 0 < 2 * t)).mpr
          (by linarith only [sq_nonneg (1 - t * h z)] : 2 * t * h z ≤ 1 + t ^ 2 * (h z) ^ 2)
        have hrw : (1 + t ^ 2 * (h z) ^ 2) / (2 * t) =
            (1 / (2 * t)) * 1 + (t / 2) * (h z) ^ 2 := by field_simp [ht_pos.ne']
        linarith only [h1, hdiv, hrw]
      · rw [phaseCutoff_eq_one_of_le hM (not_lt.mp hzS), sub_self, zero_mul,
          Set.indicator_of_notMem hzS, mul_zero, zero_add]; positivity
    have hrhs_int : Integrable (fun z ↦
        (1 / (2 * t)) * S.indicator (1 : (Fin n → ℂ) → ℝ) z + (t / 2) * (h z) ^ 2) μ :=
      (hind_int.const_mul _).add (hh_sq_int.const_mul _)
    have hmono := integral_mono hlhs_int hrhs_int hpt
    rw [integral_add (hind_int.const_mul _) (hh_sq_int.const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator_one hS_meas] at hmono
    have hfirst : (1 / (2 * t)) * μ.real S ≤ (1 / 2) * t := by
      calc (1 / (2 * t)) * μ.real S
          ≤ (1 / (2 * t)) * Real.exp (-(M ^ 2) / R ^ 2) :=
            mul_le_mul_of_nonneg_left hS_prob (by positivity)
        _ = (1 / 2) * (Real.exp (-(M ^ 2) / R ^ 2) * (Real.exp (-(M ^ 2) / (2 * R ^ 2)))⁻¹) := by
            dsimp [t]; ring
        _ = (1 / 2) * t := by rw [← Real.exp_neg, ← Real.exp_add]; congr 2; ring
    have hsec : (t / 2) * ∫ z, (h z) ^ 2 ∂μ ≤ (t / 2) * B₂ :=
      mul_le_mul_of_nonneg_left hh_sq_le (by positivity)
    linarith only [hmono, hfirst, hsec,
      show (1 / 2) * t + (t / 2) * B₂ = ((1 + B₂) / 2) * t by ring]

/-! ### 2. Uniform Directional Gradient Lower Bound -/

private lemma re_inner_linearComb_phaseQuarticGrad_eq {n m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (x_s x : EuclideanSpace ℂ (Fin n)) (lam μ_c : ℝ) :
    (⟪lam • x + μ_c • x_s,
        phaseQuarticGrad v (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖) x⟫_ℂ).re =
      (1 / (m : ℝ)) * ∑ k : Fin m,
          (lam * ‖⟪v k, x⟫_ℂ‖ ^ 4 +
            μ_c * ‖⟪v k, x⟫_ℂ‖ ^ 2 * (star ⟪v k, x_s⟫_ℂ * ⟪v k, x⟫_ℂ).re) -
        lam * ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2) -
        μ_c * ((1 / (m : ℝ)) * ∑ k : Fin m,
          ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * (star ⟪v k, x_s⟫_ℂ * ⟪v k, x⟫_ℂ).re) := by
  rw [phaseQuarticGrad_def, inner_smul_right_eq_smul, inner_sum, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  have hterm (k : Fin m) :
      (⟪lam • x + μ_c • x_s,
        (‖⟪v k, x⟫_ℂ‖ ^ 2 - ‖⟪v k, x_s⟫_ℂ‖ ^ 2) • (⟪v k, x⟫_ℂ • v k)⟫_ℂ).re =
      (lam * ‖⟪v k, x⟫_ℂ‖ ^ 4 +
          μ_c * ‖⟪v k, x⟫_ℂ‖ ^ 2 * (star ⟪v k, x_s⟫_ℂ * ⟪v k, x⟫_ℂ).re) -
        lam * (‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2) -
        μ_c * (‖⟪v k, x_s⟫_ℂ‖ ^ 2 * (star ⟪v k, x_s⟫_ℂ * ⟪v k, x⟫_ℂ).re) := by
    rw [inner_smul_right_eq_smul, inner_smul_right, inner_add_left, inner_smul_left_eq_smul,
      inner_smul_left_eq_smul, ← inner_conj_symm x (v k), ← inner_conj_symm x_s (v k),
      show ‖⟪v k, x⟫_ℂ‖ ^ 4 = (‖⟪v k, x⟫_ℂ‖ ^ 2) ^ 2 by ring]
    simp only [Complex.real_smul, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private lemma linearComb_quad_bounds {lam μ_c : ℝ} (hlam : 0 < lam) (g w : ℂ) :
    let A : ℝ := μ_c ^ 2 / (4 * lam)
    0 ≤ lam * ‖w‖ ^ 4 + μ_c * ‖w‖ ^ 2 * (star g * w).re + A * ‖g‖ ^ 2 * ‖w‖ ^ 2 ∧
    lam * ‖w‖ ^ 4 + μ_c * ‖w‖ ^ 2 * (star g * w).re + A * ‖g‖ ^ 2 * ‖w‖ ^ 2 ≤
      2 * lam * ‖w‖ ^ 4 + 2 * A * ‖g‖ ^ 2 * ‖w‖ ^ 2 := by
  dsimp only
  have hre : |μ_c * (star g * w).re| ≤ |μ_c| * (‖g‖ * ‖w‖) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_star_mul_le g w) (abs_nonneg μ_c)
  have h1 : -(lam * ‖w‖ ^ 2 + (μ_c ^ 2 / (4 * lam)) * ‖g‖ ^ 2) ≤ μ_c * (star g * w).re ∧
      μ_c * (star g * w).re ≤ lam * ‖w‖ ^ 2 + (μ_c ^ 2 / (4 * lam)) * ‖g‖ ^ 2 := by
    have h4 : 4 * lam * (|μ_c| * (‖g‖ * ‖w‖)) ≤ 4 * lam ^ 2 * ‖w‖ ^ 2 + μ_c ^ 2 * ‖g‖ ^ 2 := by
      nlinarith only [sq_nonneg (2 * lam * ‖w‖ - |μ_c| * ‖g‖), sq_abs μ_c]
    have hdiv := (le_div_iff₀' (by positivity : 0 < 4 * lam)).mpr h4
    have hrw : (4 * lam ^ 2 * ‖w‖ ^ 2 + μ_c ^ 2 * ‖g‖ ^ 2) / (4 * lam) =
        lam * ‖w‖ ^ 2 + (μ_c ^ 2 / (4 * lam)) * ‖g‖ ^ 2 := by field_simp [hlam.ne']
    exact abs_le.mp (hre.trans (by linarith only [hdiv, hrw]))
  constructor <;> nlinarith [sq_nonneg ‖w‖, h1.1, h1.2]

private lemma linearComb_cutoff_lipschitz {lam μ_c M : ℝ} (hlam : 0 < lam) (hM : 0 < M) (g : ℂ) :
    let A : ℝ := μ_c ^ 2 / (4 * lam)
    let f : ℂ → ℝ := fun w ↦ phaseCutoff M (‖w‖ ^ 2) *
      (lam * ‖w‖ ^ 4 + μ_c * ‖w‖ ^ 2 * (star g * w).re + A * ‖g‖ ^ 2 * ‖w‖ ^ 2)
    (∀ w, |f w| ≤ (32 * lam * M ^ 4 + 8 * A * M ^ 2 + 1) * (1 + ‖g‖ ^ 2)) ∧
    (∀ w₁ w₂, |f w₁ - f w₂| ≤
      (160 * lam * M ^ 3 + 12 * |μ_c| * M ^ 2 + 36 * A * M + 1) * (1 + ‖g‖ ^ 2) * ‖w₁ - w₂‖) := by
  intro A f
  have hA : 0 ≤ A := by positivity
  have hzero (w : ℂ) (hw : 2 * M ≤ ‖w‖) : f w = 0 := by
    have hge : 2 * M ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith only [hw, hM, norm_nonneg w]
    simp only [f, phaseCutoff_eq_zero_of_ge hM hge, zero_mul]
  have hq_bd (w : ℂ) (hw : ‖w‖ ≤ 2 * M) :
      0 ≤ lam * ‖w‖ ^ 4 + μ_c * ‖w‖ ^ 2 * (star g * w).re + A * ‖g‖ ^ 2 * ‖w‖ ^ 2 ∧
      lam * ‖w‖ ^ 4 + μ_c * ‖w‖ ^ 2 * (star g * w).re + A * ‖g‖ ^ 2 * ‖w‖ ^ 2 ≤
        (32 * lam * M ^ 4 + 8 * A * M ^ 2) * (1 + ‖g‖ ^ 2) := by
    have hb := linearComb_quad_bounds (μ_c := μ_c) hlam g w
    have hw2 : ‖w‖ ^ 2 ≤ 4 * M ^ 2 := by nlinarith only [hw, hM, norm_nonneg w]
    have hw4 : ‖w‖ ^ 4 ≤ 16 * M ^ 4 := by nlinarith only [hw2, sq_nonneg ‖w‖, sq_nonneg M]
    have h1 : 2 * lam * ‖w‖ ^ 4 ≤ 32 * lam * M ^ 4 := by nlinarith only [hw4, hlam]
    have h2 : 2 * A * ‖g‖ ^ 2 * ‖w‖ ^ 2 ≤ 8 * A * M ^ 2 * ‖g‖ ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_left hw2 (by positivity : 0 ≤ 2 * A * ‖g‖ ^ 2)]
    refine ⟨hb.1, hb.2.trans ?_⟩
    have hnn1 : 0 ≤ 32 * lam * M ^ 4 * ‖g‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ 8 * A * M ^ 2 := by positivity
    linarith only [h1, h2, hnn1, hnn2, show (32 * lam * M ^ 4 + 8 * A * M ^ 2) * (1 + ‖g‖ ^ 2) =
      32 * lam * M ^ 4 + 8 * A * M ^ 2 * ‖g‖ ^ 2 + 32 * lam * M ^ 4 * ‖g‖ ^ 2 +
        8 * A * M ^ 2 by ring]
  refine ⟨fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · by_cases hw : 2 * M ≤ ‖w‖
    · rw [hzero w hw, abs_zero]; positivity
    · have hq := hq_bd w (not_le.mp hw).le
      rw [abs_of_nonneg (mul_nonneg (phaseCutoff_nonneg _ _) hq.1)]
      calc f w ≤ 1 * ((32 * lam * M ^ 4 + 8 * A * M ^ 2) * (1 + ‖g‖ ^ 2)) :=
            mul_le_mul (phaseCutoff_le_one _ _) hq.2 hq.1 zero_le_one
        _ ≤ (32 * lam * M ^ 4 + 8 * A * M ^ 2 + 1) * (1 + ‖g‖ ^ 2) := by
          nlinarith only [sq_nonneg ‖g‖]
  · refine lipschitz_of_zero_outside_closedBall (R₀ := 2 * M) (by positivity)
      (by positivity) hzero (fun z₁ z₂ h1 h2 ↦ ?_) w₁ w₂
    set φ₁ := phaseCutoff M (‖z₁‖ ^ 2); set φ₂ := phaseCutoff M (‖z₂‖ ^ 2)
    set q₁ := lam * ‖z₁‖ ^ 4 + μ_c * ‖z₁‖ ^ 2 * (star g * z₁).re + A * ‖g‖ ^ 2 * ‖z₁‖ ^ 2
    set q₂ := lam * ‖z₂‖ ^ 4 + μ_c * ‖z₂‖ ^ 2 * (star g * z₂).re + A * ‖g‖ ^ 2 * ‖z₂‖ ^ 2
    have hd : |‖z₁‖ - ‖z₂‖| ≤ ‖z₁ - z₂‖ := abs_norm_sub_norm_le z₁ z₂
    have hadd1 : ‖z₁‖ + ‖z₂‖ ≤ 4 * M := by linarith
    have hd2 : |‖z₁‖ ^ 2 - ‖z₂‖ ^ 2| ≤ 4 * M * ‖z₁ - z₂‖ := by
      rw [show ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 = (‖z₁‖ - ‖z₂‖) * (‖z₁‖ + ‖z₂‖) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ‖z₁‖ + ‖z₂‖)]
      exact (mul_le_mul hd hadd1 (by positivity) (norm_nonneg _)).trans_eq (by ring)
    have hsq1 : ‖z₁‖ ^ 2 ≤ 4 * M ^ 2 := by nlinarith only [h1, hM, norm_nonneg z₁]
    have hsq2 : ‖z₂‖ ^ 2 ≤ 4 * M ^ 2 := by nlinarith only [h2, hM, norm_nonneg z₂]
    have hadd2 : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 ≤ 8 * M ^ 2 := by linarith
    have hd4 : |‖z₁‖ ^ 4 - ‖z₂‖ ^ 4| ≤ 32 * M ^ 3 * ‖z₁ - z₂‖ := by
      rw [show ‖z₁‖ ^ 4 - ‖z₂‖ ^ 4 = (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2) * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2)]
      exact (mul_le_mul hd2 hadd2 (by positivity) (by positivity)).trans_eq (by ring)
    have hφ_diff : |φ₁ - φ₂| ≤ (4 / M) * ‖z₁ - z₂‖ := by
      calc |φ₁ - φ₂| ≤ |‖z₁‖ ^ 2 - ‖z₂‖ ^ 2| / M ^ 2 := abs_phaseCutoff_sub_le hM _ _
        _ ≤ (4 * M * ‖z₁ - z₂‖) / M ^ 2 := div_le_div_of_nonneg_right hd2 (sq_nonneg M)
        _ = (4 / M) * ‖z₁ - z₂‖ := by field_simp [hM.ne']
    have hterm1 : |(φ₁ - φ₂) * q₁| ≤
        (128 * lam * M ^ 3 + 32 * A * M) * (1 + ‖g‖ ^ 2) * ‖z₁ - z₂‖ := by
      rw [abs_mul, abs_of_nonneg (hq_bd z₁ h1).1]
      exact (mul_le_mul hφ_diff (hq_bd z₁ h1).2 (hq_bd z₁ h1).1 (by positivity)).trans_eq
        (by field_simp [hM.ne']; ring)
    have hcross : |‖z₁‖ ^ 2 * (star g * z₁).re - ‖z₂‖ ^ 2 * (star g * z₂).re| ≤
        12 * M ^ 2 * (1 + ‖g‖ ^ 2) * ‖z₁ - z₂‖ := by
      rw [show ‖z₁‖ ^ 2 * (star g * z₁).re - ‖z₂‖ ^ 2 * (star g * z₂).re =
        (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2) * (star g * z₁).re + ‖z₂‖ ^ 2 * (star g * (z₁ - z₂)).re by
          simp only [mul_sub, Complex.sub_re]; ring]
      have ha : |(‖z₁‖ ^ 2 - ‖z₂‖ ^ 2) * (star g * z₁).re| ≤ 8 * M ^ 2 * ‖g‖ * ‖z₁ - z₂‖ := by
        rw [abs_mul]
        exact (mul_le_mul hd2 ((abs_re_star_mul_le g z₁).trans
          (mul_le_mul_of_nonneg_left h1 (norm_nonneg g))) (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      have hb : |‖z₂‖ ^ 2 * (star g * (z₁ - z₂)).re| ≤ 4 * M ^ 2 * ‖g‖ * ‖z₁ - z₂‖ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul hsq2 (abs_re_star_mul_le g (z₁ - z₂)) (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by nlinarith only [sq_nonneg (‖g‖ - 1)] : ‖g‖ ≤ 1 + ‖g‖ ^ 2)
        (by positivity : 0 ≤ 12 * M ^ 2)) (norm_nonneg (z₁ - z₂))
      exact ((abs_add_le _ _).trans (by linarith only [ha, hb])).trans hmul
    have hq_diff : |q₁ - q₂| ≤
        (32 * lam * M ^ 3 + 12 * |μ_c| * M ^ 2 + 4 * A * M) * (1 + ‖g‖ ^ 2) * ‖z₁ - z₂‖ := by
      rw [show q₁ - q₂ = lam * (‖z₁‖ ^ 4 - ‖z₂‖ ^ 4) +
          μ_c * (‖z₁‖ ^ 2 * (star g * z₁).re - ‖z₂‖ ^ 2 * (star g * z₂).re) +
          A * ‖g‖ ^ 2 * (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2) by dsimp only [q₁, q₂]; ring]
      have ht1 : |lam * (‖z₁‖ ^ 4 - ‖z₂‖ ^ 4)| ≤
          32 * lam * M ^ 3 * (1 + ‖g‖ ^ 2) * ‖z₁ - z₂‖ := by
        rw [abs_mul, abs_of_pos hlam]
        linarith only [mul_le_mul_of_nonneg_left hd4 hlam.le,
          le_mul_of_one_le_right (by positivity : 0 ≤ 32 * lam * M ^ 3 * ‖z₁ - z₂‖)
            (by linarith [sq_nonneg ‖g‖] : (1 : ℝ) ≤ 1 + ‖g‖ ^ 2)]
      have ht2 : |μ_c * (‖z₁‖ ^ 2 * (star g * z₁).re - ‖z₂‖ ^ 2 * (star g * z₂).re)| ≤
          12 * |μ_c| * M ^ 2 * (1 + ‖g‖ ^ 2) * ‖z₁ - z₂‖ := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hcross (abs_nonneg μ_c)).trans_eq (by ring)
      have ht3 : |A * ‖g‖ ^ 2 * (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2)| ≤
          4 * A * M * (1 + ‖g‖ ^ 2) * ‖z₁ - z₂‖ := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A * ‖g‖ ^ 2)]
        linarith only [mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ A * ‖g‖ ^ 2),
          mul_le_mul_of_nonneg_left (by linarith : ‖g‖ ^ 2 ≤ 1 + ‖g‖ ^ 2)
            (by positivity : 0 ≤ 4 * A * M * ‖z₁ - z₂‖)]
      have htri1 := abs_add_le (lam * (‖z₁‖ ^ 4 - ‖z₂‖ ^ 4) +
          μ_c * (‖z₁‖ ^ 2 * (star g * z₁).re - ‖z₂‖ ^ 2 * (star g * z₂).re))
        (A * ‖g‖ ^ 2 * (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2))
      have htri2 := abs_add_le (lam * (‖z₁‖ ^ 4 - ‖z₂‖ ^ 4))
        (μ_c * (‖z₁‖ ^ 2 * (star g * z₁).re - ‖z₂‖ ^ 2 * (star g * z₂).re))
      linarith only [htri1, htri2, ht1, ht2, ht3]
    have hterm2 : |φ₂ * (q₁ - q₂)| ≤
        (32 * lam * M ^ 3 + 12 * |μ_c| * M ^ 2 + 4 * A * M) * (1 + ‖g‖ ^ 2) * ‖z₁ - z₂‖ := by
      rw [abs_mul, abs_of_nonneg (phaseCutoff_nonneg _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (phaseCutoff_le_one _ _)).trans hq_diff
    rw [show f z₁ - f z₂ = (φ₁ - φ₂) * q₁ + φ₂ * (q₁ - q₂) by dsimp only [f, φ₁, φ₂, q₁, q₂]; ring]
    have hfinal := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hnn : 0 ≤ (1 + ‖g‖ ^ 2) * ‖z₁ - z₂‖ := by positivity
    linarith only [hfinal, hnn]

private lemma linearComb_cutoff_integral_ge {n : ℕ} {lam μ_c R M : ℝ}
    (hlam : 0 < lam) (hR : 0 < R) (hM : 0 < M)
    {x_s x : EuclideanSpace ℂ (Fin n)} (hxs : ‖x_s‖ = 1) (hx : ‖x‖ ≤ R) :
    let A : ℝ := μ_c ^ 2 / (4 * lam)
    let G : (Fin n → ℂ) → ℝ := fun z ↦
      phaseCutoff M (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2) *
        (lam * ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 4 +
          μ_c * ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2 *
            (star ⟪WithLp.toLp 2 z, x_s⟫_ℂ * ⟪WithLp.toLp 2 z, x⟫_ℂ).re +
          A * ‖⟪WithLp.toLp 2 z, x_s⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2)
    lam * (2 * ‖x‖ ^ 4) + μ_c * (2 * ‖x‖ ^ 2 * (⟪x_s, x⟫_ℂ).re) +
        A * (‖x‖ ^ 2 + ‖⟪x_s, x⟫_ℂ‖ ^ 2) -
        ((1 + 192 * lam ^ 2 * R ^ 8 + 192 * A ^ 2 * R ^ 4) / 2) *
          Real.exp (-(M ^ 2) / (2 * R ^ 2)) ≤
      ∫ z, G z ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 := by
  intro A G
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let H : (Fin n → ℂ) → ℝ := fun z ↦
    lam * ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 4 +
      μ_c * ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2 *
        (star ⟪WithLp.toLp 2 z, x_s⟫_ℂ * ⟪WithLp.toLp 2 z, x⟫_ℂ).re +
      A * ‖⟪WithLp.toLp 2 z, x_s⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2
  have hi1 := integrable_and_integral_re_four_inner x x x x
  have hi2 := integrable_and_integral_re_four_inner x x x_s x
  have hi3 := integrable_and_integral_re_four_inner x_s x_s x x
  rw [show (fun z : Fin n → ℂ ↦ (⟪x, WithLp.toLp 2 z⟫_ℂ * star ⟪x, WithLp.toLp 2 z⟫_ℂ *
      ⟪x, WithLp.toLp 2 z⟫_ℂ * star ⟪x, WithLp.toLp 2 z⟫_ℂ).re) =
      fun z ↦ ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 4 from funext fun z ↦ by
    rw [norm_inner_symm, show ‖⟪x, WithLp.toLp 2 z⟫_ℂ‖ ^ 4 = (‖⟪x, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2
      by ring]; simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring] at hi1
  rw [show (fun z : Fin n → ℂ ↦ (⟪x, WithLp.toLp 2 z⟫_ℂ * star ⟪x, WithLp.toLp 2 z⟫_ℂ *
      ⟪x_s, WithLp.toLp 2 z⟫_ℂ * star ⟪x, WithLp.toLp 2 z⟫_ℂ).re) =
      fun z ↦ ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2 *
        (star ⟪WithLp.toLp 2 z, x_s⟫_ℂ * ⟪WithLp.toLp 2 z, x⟫_ℂ).re from funext fun z ↦ by
    rw [norm_inner_symm, show ⟪WithLp.toLp 2 z, x_s⟫_ℂ = star ⟪x_s, WithLp.toLp 2 z⟫_ℂ from
        (inner_conj_symm _ _).symm,
      show ⟪WithLp.toLp 2 z, x⟫_ℂ = star ⟪x, WithLp.toLp 2 z⟫_ℂ from
        (inner_conj_symm _ _).symm, star_star]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring] at hi2
  rw [show (fun z : Fin n → ℂ ↦ (⟪x_s, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ *
      ⟪x, WithLp.toLp 2 z⟫_ℂ * star ⟪x, WithLp.toLp 2 z⟫_ℂ).re) =
      fun z ↦ ‖⟪WithLp.toLp 2 z, x_s⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2 from funext fun z ↦ by
    rw [norm_inner_symm (WithLp.toLp 2 z) x_s, norm_inner_symm (WithLp.toLp 2 z) x]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring] at hi3
  let h1f : (Fin n → ℂ) → ℝ := fun z ↦ lam * ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 4
  let h2f : (Fin n → ℂ) → ℝ := fun z ↦ μ_c * (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2 *
    (star ⟪WithLp.toLp 2 z, x_s⟫_ℂ * ⟪WithLp.toLp 2 z, x⟫_ℂ).re)
  let h3f : (Fin n → ℂ) → ℝ := fun z ↦ A * (‖⟪WithLp.toLp 2 z, x_s⟫_ℂ‖ ^ 2 *
    ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2)
  have hH_fun : H = fun z ↦ (h1f z + h2f z) + h3f z := funext fun z ↦ by
    dsimp only [H, h1f, h2f, h3f]; ring
  have hH_int : Integrable H μ := by
    rw [hH_fun]; exact ((hi1.1.const_mul lam).add (hi2.1.const_mul μ_c)).add (hi3.1.const_mul A)
  have hH_mean : ∫ z, H z ∂μ = lam * (2 * ‖x‖ ^ 4) +
      μ_c * (2 * ‖x‖ ^ 2 * (⟪x_s, x⟫_ℂ).re) + A * (‖x‖ ^ 2 + ‖⟪x_s, x⟫_ℂ‖ ^ 2) := by
    rw [hH_fun, integral_add (f := fun z ↦ h1f z + h2f z) (g := h3f)
        ((hi1.1.const_mul lam).add (hi2.1.const_mul μ_c)) (hi3.1.const_mul A),
      integral_add (f := h1f) (g := h2f) (hi1.1.const_mul lam) (hi2.1.const_mul μ_c)]
    dsimp only [h1f, h2f, h3f]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, hi1.2, hi2.2, hi3.2,
      show ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) by rw [inner_self_eq_norm_sq_to_K]; simp,
      show ⟪x_s, x_s⟫_ℂ = 1 by rw [inner_self_eq_norm_sq_to_K, hxs]; simp,
      show ⟪x_s, x⟫_ℂ * ⟪x, x_s⟫_ℂ = ((‖⟪x_s, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) by
        conv_lhs => rw [← inner_conj_symm x x_s]
        rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]]
    simp only [one_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]; ring
  have hG_int : Integrable G μ := hH_int.bdd_mul (c := 1)
    (continuous_phaseCutoff_inner M x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (phaseCutoff_nonneg _ _)]; exact phaseCutoff_le_one _ _)
  have hH_sq_bound : Integrable (fun z ↦ (H z) ^ 2) μ ∧
      ∫ z, (H z) ^ 2 ∂μ ≤ 192 * lam ^ 2 * R ^ 8 + 192 * A ^ 2 * R ^ 4 := by
    by_cases hx0 : x = 0
    · have hz : ∀ z : Fin n → ℂ, (H z) ^ 2 = 0 := fun z ↦ by simp [H, hx0]
      simp_rw [hz]; exact ⟨integrable_zero _ _ _, by rw [integral_zero]; positivity⟩
    · have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : EuclideanSpace ℂ (Fin n) := (‖x‖⁻¹ : ℝ) • x
      have hu : ‖u‖ = 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn_pos.le),
          inv_mul_cancel₀ hxn_pos.ne']
      have hu4 := norm_inner_even_pow_gaussian hu 4
      have hxs4 := norm_inner_even_pow_gaussian hxs 4
      have hfact4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hfact4] at hu4 hxs4
      have hdom_int : Integrable (fun z : Fin n → ℂ ↦
          (8 * lam ^ 2 * ‖x‖ ^ 8 + 4 * A ^ 2 * ‖x‖ ^ 4) * (‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 +
            (4 * A ^ 2 * ‖x‖ ^ 4) * (‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) μ :=
        (hu4.1.const_mul _).add (hxs4.1.const_mul _)
      have hpt (z : Fin n → ℂ) : (H z) ^ 2 ≤
          (8 * lam ^ 2 * ‖x‖ ^ 8 + 4 * A ^ 2 * ‖x‖ ^ 4) * (‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 +
            (4 * A ^ 2 * ‖x‖ ^ 4) * (‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 := by
        have hb := linearComb_quad_bounds (μ_c := μ_c) hlam
          ⟪WithLp.toLp 2 z, x_s⟫_ℂ ⟪WithLp.toLp 2 z, x⟫_ℂ
        have hxu : x = ‖x‖ • u := by
          dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hxn_pos.ne', one_smul]
        have hsc : ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 * ‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by
          conv_lhs => rw [norm_inner_symm, hxu]
          rw [inner_smul_left_eq_smul, norm_smul, Real.norm_of_nonneg hxn_pos.le, mul_pow]
        have hgsym : ‖⟪WithLp.toLp 2 z, x_s⟫_ℂ‖ ^ 2 = ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by
          rw [norm_inner_symm]
        set a := ‖⟪u, WithLp.toLp 2 z⟫_ℂ‖ ^ 2; set b := ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2
        have h4 : ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 4 = ‖x‖ ^ 4 * a ^ 2 := by
          rw [show ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 4 = (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2) ^ 2 by ring,
            hsc]; ring
        have hH_le : H z ≤ 2 * lam * ‖x‖ ^ 4 * a ^ 2 + 2 * A * ‖x‖ ^ 2 * (b * a) := by
          have hb2 := hb.2; rw [h4, hsc, hgsym] at hb2
          dsimp only [H]; rw [h4, hsc, hgsym]; linarith only [hb2]
        have hH_sq : (H z) ^ 2 ≤
            8 * lam ^ 2 * ‖x‖ ^ 8 * a ^ 4 + 8 * A ^ 2 * ‖x‖ ^ 4 * (b ^ 2 * a ^ 2) := by
          nlinarith only [pow_le_pow_left₀ hb.1 hH_le 2,
            sq_nonneg (2 * lam * ‖x‖ ^ 4 * a ^ 2 - 2 * A * ‖x‖ ^ 2 * (b * a))]
        have hba : 8 * A ^ 2 * ‖x‖ ^ 4 * (b ^ 2 * a ^ 2) ≤
            4 * A ^ 2 * ‖x‖ ^ 4 * (a ^ 4 + b ^ 4) := by
          linarith only [mul_le_mul_of_nonneg_left
            (by nlinarith only [sq_nonneg (a ^ 2 - b ^ 2)] : 2 * (b ^ 2 * a ^ 2) ≤ a ^ 4 + b ^ 4)
            (by positivity : 0 ≤ 4 * A ^ 2 * ‖x‖ ^ 4)]
        linarith only [hH_sq, hba]
      have hint : Integrable (fun z ↦ (H z) ^ 2) μ :=
        hdom_int.mono' (by fun_prop : Continuous fun z ↦ (H z) ^ 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
      refine ⟨hint, (integral_mono hint hdom_int hpt).trans ?_⟩
      rw [integral_add (hu4.1.const_mul _) (hxs4.1.const_mul _), integral_const_mul,
        integral_const_mul, hu4.2, hxs4.2]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hx 4, pow_le_pow_left₀ (norm_nonneg _) hx 8,
        sq_nonneg A, sq_nonneg lam]
  have htail := integral_one_sub_phaseCutoff_mul_le hM hR (by positivity) hx
    (fun z ↦ (linearComb_quad_bounds (μ_c := μ_c) hlam _ _).1)
    (fun hx0 z ↦ by simp [hx0]) hH_int hH_sq_bound.1 hH_sq_bound.2
  have hsub : ∫ z, (1 - phaseCutoff M (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2)) * H z ∂μ =
      ∫ z, H z ∂μ - ∫ z, G z ∂μ := by
    rw [← integral_sub hH_int hG_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by dsimp only [G, H]; ring)
  linarith only [hH_mean, htail, hsub]

private lemma linear_cubic_term_concentration {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ C > 0, ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m → C * (n : ℝ) * (Real.log n) ^ 3 ≤ (m : ℝ) →
      ∀ {x_s : EuclideanSpace ℂ (Fin n)}, ‖x_s‖ = 1 →
        (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
          {w : Fin m → Fin n → ℂ |
            ¬ ∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ ≤ R →
              |(1 / (m : ℝ)) * ∑ k : Fin m,
                  ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖ ^ 2 *
                    (star ⟪WithLp.toLp 2 (w k), x_s⟫_ℂ * ⟪WithLp.toLp 2 (w k), x⟫_ℂ).re -
                2 * (⟪x_s, x⟫_ℂ).re| ≤ δ} ≤
          3 / (m : ℝ) := by
  let ε : ℝ := min 1 (δ / (2 * R))
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  obtain ⟨C₀, hC₀, hconc⟩ := pow4_net_concentration_pi (k_log := 2) (k_net := 1)
    (by norm_num) le_rfl le_rfl (by norm_num) (a₀ := 1) zero_le_one hε
    ((min_le_left _ _).trans (by norm_num))
  refine ⟨max C₀ 972, by positivity, fun {n m} hn hm hCm {x_s} hxs ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  have hlogn := half_lt_log_of_two_le hn
  have hlogn_nn : 0 ≤ Real.log n := by linarith
  have hlogn3 : (1 / 8 : ℝ) < (Real.log n) ^ 3 := by
    nlinarith only [hlogn, sq_nonneg (Real.log n)]
  have hC₀m : C₀ * (n : ℝ) * (Real.log n) ^ (2 * 2 - 1) ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₀ 972)
      (Nat.cast_nonneg _)) (by positivity)).trans hCm
  have h972m : 972 * (n : ℝ) * (Real.log n) ^ 3 ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C₀ 972)
      (Nat.cast_nonneg _)) (by positivity)).trans hCm
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm243 : (243 : ℝ) ≤ m := by
    have hprod : (1 / 4 : ℝ) ≤ (n : ℝ) * (Real.log n) ^ 3 := by nlinarith only [hn2, hlogn3]
    linarith only [h972m, hprod]
  obtain ⟨N, hN_mem, hN_cov, hN_card⟩ :=
    exists_quarter_net_complex_submodule (⊤ : Submodule ℝ (EuclideanSpace ℂ (Fin n)))
  let F : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ := fun y z ↦
    ‖⟪WithLp.toLp 2 z, x_s⟫_ℂ‖ ^ 2 *
      (star ⟪WithLp.toLp 2 z, x_s⟫_ℂ * ⟪WithLp.toLp 2 z, y⟫_ℂ).re
  let mean : EuclideanSpace ℂ (Fin n) → ℝ := fun y ↦ 2 * (⟪x_s, y⟫_ℂ).re
  have hF_four (y : EuclideanSpace ℂ (Fin n)) : F y = fun z ↦
      (⟪x_s, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ *
        ⟪x_s, WithLp.toLp 2 z⟫_ℂ * star ⟪y, WithLp.toLp 2 z⟫_ℂ).re := funext fun z ↦ by
    dsimp only [F]
    rw [norm_inner_symm (WithLp.toLp 2 z) x_s,
      show ⟪WithLp.toLp 2 z, x_s⟫_ℂ = star ⟪x_s, WithLp.toLp 2 z⟫_ℂ from
        (inner_conj_symm _ _).symm,
      show ⟪WithLp.toLp 2 z, y⟫_ℂ = star ⟪y, WithLp.toLp 2 z⟫_ℂ from
        (inner_conj_symm _ _).symm, star_star]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hF_int (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) : Integrable (F y) μ := by
    rw [hF_four]; exact (integrable_and_integral_re_four_inner x_s x_s x_s y).1
  have hF_mean (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) : ∫ z, F y z ∂μ = mean y := by
    rw [hF_four, (integrable_and_integral_re_four_inner x_s x_s x_s y).2]
    have hxsxs : ⟪x_s, x_s⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hxs]; simp
    rw [hxsxs, one_mul, mul_one]; simp only [mean, Complex.add_re]; ring
  have hmean_bd (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ N) : |mean y| ≤ 4 := by
    have hcs : |(⟪x_s, y⟫_ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm (𝕜 := ℂ) x_s y).trans (by rw [hxs, one_mul]; exact (hN_mem y hy).2))
    dsimp only [mean]; rw [abs_mul, abs_of_pos zero_lt_two]; linarith
  have hF_sq (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) (z : Fin n → ℂ) :
      (F y z) ^ 2 ≤ 1 * ((‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 +
        (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) := by
    dsimp only [F]
    rw [norm_inner_symm (WithLp.toLp 2 z) x_s, mul_pow, one_mul]
    set a := ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2; set b := ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2
    have hre2 : ((star ⟪WithLp.toLp 2 z, x_s⟫_ℂ * ⟪WithLp.toLp 2 z, y⟫_ℂ).re) ^ 2 ≤ a * b := by
      rw [← sq_abs]
      have h1 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_re_star_mul_le ⟪WithLp.toLp 2 z, x_s⟫_ℂ ⟪WithLp.toLp 2 z, y⟫_ℂ) 2
      rw [mul_pow, norm_inner_symm (WithLp.toLp 2 z) x_s, norm_inner_symm (WithLp.toLp 2 z) y] at h1
      exact h1
    have h3 : a ^ 2 * ((star ⟪WithLp.toLp 2 z, x_s⟫_ℂ * ⟪WithLp.toLp 2 z, y⟫_ℂ).re) ^ 2 ≤
        a ^ 3 * b := (mul_le_mul_of_nonneg_left hre2 (sq_nonneg a)).trans_eq (by ring)
    have h4 : a ^ 3 * b ≤ a ^ 4 + b ^ 4 := by
      rcases le_total b a with hba | hab
      · linarith only [(mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ a ^ 3)).trans_eq
          (by ring : a ^ 3 * a = a ^ 4), pow_nonneg (sq_nonneg ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖) 4]
      · linarith only [(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hab 3)
          (sq_nonneg _)).trans_eq (by ring : b ^ 3 * b = b ^ 4),
          pow_nonneg (sq_nonneg ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖) 4]
    exact h3.trans h4
  have hF_trunc (τ' : ℝ) (hτ' : 10 ≤ τ') (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N)
      (z : Fin n → ℂ) (hz : ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 ≤ τ') :
      |F y z| ≤ τ' ^ 2 * (1 / 2 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) := by
    dsimp only [F]
    rw [norm_inner_symm (WithLp.toLp 2 z) x_s, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ≤ 1 / 2 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ - 1 / 2)]
    have h2 : ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ≤ τ' := by
      nlinarith only [hz, hτ', norm_nonneg ⟪x_s, WithLp.toLp 2 z⟫_ℂ]
    have hre := abs_re_star_mul_le ⟪WithLp.toLp 2 z, x_s⟫_ℂ ⟪WithLp.toLp 2 z, y⟫_ℂ
    rw [norm_inner_symm (WithLp.toLp 2 z) x_s, norm_inner_symm (WithLp.toLp 2 z) y] at hre
    exact (mul_le_mul hz (hre.trans (mul_le_mul h2 h1 (norm_nonneg _) (by linarith)))
      (abs_nonneg _) (by linarith)).trans_eq (by ring)
  let E_trunc : Set (Fin m → Fin n → ℂ) :=
    {w | ∀ r : Fin m, ‖⟪x_s, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤
      max ((((1 : ℕ) : ℝ) + 1) * Real.log m) 10}
  have hnet_fail := hconc hn hm hC₀m hxs (fun y hy ↦ (hN_mem y hy).2) hN_card F mean
    hF_int hF_mean hmean_bd hF_sq hF_trunc
  rw [pow_one] at hnet_fail
  have hB_fail : P.real (E_truncᶜ ∪ {w | w ∈ E_trunc ∧
      ∃ y ∈ N, ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y|}) ≤ 3 / (m : ℝ) :=
    (measureReal_union_le _ _).trans ((add_le_add
      (trunc_compl_le_inv_m (by exact_mod_cast hm243) hxs) hnet_fail).trans_eq (by ring))
  refine (measureReal_mono fun w hw ↦ ?_).trans hB_fail
  by_contra hwB
  have hnet_ok : ∀ y ∈ N, |(1 / (m : ℝ)) * ∑ r : Fin m, F y (w r) - mean y| ≤ ε := by
    intro y hy; by_contra hgt; push Not at hgt
    by_cases hEt : w ∈ E_trunc
    · exact hwB (Or.inr ⟨hEt, y, hy, hgt.le⟩)
    · exact hwB (Or.inl hEt)
  let v : Fin m → EuclideanSpace ℂ (Fin n) := fun r ↦ WithLp.toLp 2 (w r)
  let L_lin : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (1 / (m : ℝ)) * ∑ r : Fin m, F x (w r) - mean x
      map_add' := fun x₁ x₂ ↦ by
        dsimp only [F, mean]
        have hsum (r : Fin m) :
            ‖⟪v r, x_s⟫_ℂ‖ ^ 2 * (star ⟪v r, x_s⟫_ℂ * ⟪v r, x₁ + x₂⟫_ℂ).re =
            ‖⟪v r, x_s⟫_ℂ‖ ^ 2 * (star ⟪v r, x_s⟫_ℂ * ⟪v r, x₁⟫_ℂ).re +
              ‖⟪v r, x_s⟫_ℂ‖ ^ 2 * (star ⟪v r, x_s⟫_ℂ * ⟪v r, x₂⟫_ℂ).re := by
          rw [inner_add_right, mul_add, Complex.add_re]; ring
        simp_rw [show ∀ r, WithLp.toLp 2 (w r) = v r from fun _ ↦ rfl, hsum,
          Finset.sum_add_distrib, inner_add_right, Complex.add_re]; ring
      map_smul' := fun c x ↦ by
        dsimp only [F, mean, RingHom.id_apply]
        have hsum (r : Fin m) :
            ‖⟪v r, x_s⟫_ℂ‖ ^ 2 * (star ⟪v r, x_s⟫_ℂ * ⟪v r, c • x⟫_ℂ).re =
            c * (‖⟪v r, x_s⟫_ℂ‖ ^ 2 * (star ⟪v r, x_s⟫_ℂ * ⟪v r, x⟫_ℂ).re) := by
          rw [inner_smul_right_eq_smul, Complex.real_smul]
          simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        simp_rw [show ∀ r, WithLp.toLp 2 (w r) = v r from fun _ ↦ rfl, hsum, ← Finset.mul_sum,
          inner_smul_right_eq_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul]; ring }
  have hall_unit := abs_linear_le_two_mul_of_quarter_net hN_mem hN_cov
    L_lin.toContinuousLinearMap hnet_ok
  refine hw fun x hxR ↦ ?_
  let u : EuclideanSpace ℂ (Fin n) := R⁻¹ • x
  have hu1 : ‖u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (mul_le_mul_of_nonneg_left hxR (inv_nonneg.mpr hR.le)).trans_eq (inv_mul_cancel₀ hR.ne')
  have hLx : L_lin x = R * L_lin u := by
    conv_lhs => rw [show x =
      R • u by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]]
    rw [map_smul, smul_eq_mul]
  change |L_lin x| ≤ δ
  rw [hLx, abs_mul, abs_of_pos hR]
  calc R * |L_lin u| ≤ R * (2 * ε) := mul_le_mul_of_nonneg_left (hall_unit u trivial hu1) hR.le
    _ ≤ R * (2 * (δ / (2 * R))) :=
      mul_le_mul_of_nonneg_left (by linarith [min_le_right 1 (δ / (2 * R))]) hR.le
    _ = δ := by field_simp [hR.ne']

/-- Uniform directional lower bound on `Re ⟪λ x + μ x_s, phaseQuarticGrad v b x⟫_ℂ` over the
closed ball `‖x‖ ≤ R` for any `λ > 0`, `μ ∈ ℝ`, `R > 0`, and tolerance `δ > 0` at
`m ≥ C n (log n)³` (`n ≥ 2`). -/
theorem re_inner_linearComb_phaseQuarticGrad_lower_bound {lam μ_c R δ : ℝ}
    (hlam : 0 < lam) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ C > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m → C * (n : ℝ) * (Real.log n) ^ 3 ≤ (m : ℝ) →
        ∀ {x_s : EuclideanSpace ℂ (Fin n)}, ‖x_s‖ = 1 →
          1 - C_prob / (m : ℝ) ≤
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ |
                let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
                let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
                ∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ ≤ R →
                  lam * (2 * ‖x‖ ^ 4 - ‖x‖ ^ 2 - ‖⟪x_s, x⟫_ℂ‖ ^ 2) +
                      2 * μ_c * (⟪x_s, x⟫_ℂ).re * (‖x‖ ^ 2 - 1) - δ ≤
                    (⟪lam • x + μ_c • x_s, phaseQuarticGrad v b x⟫_ℂ).re} := by
  let A : ℝ := μ_c ^ 2 / (4 * lam)
  have hA : 0 ≤ A := by positivity
  let K₂ : ℝ := 1 + 192 * lam ^ 2 * R ^ 8 + 192 * A ^ 2 * R ^ 4
  have hK₂_pos : 0 < K₂ := by positivity
  let M : ℝ := Real.sqrt (2 * R ^ 2 * max 1 (Real.log (3 * K₂ / δ)))
  have hM2 : M ^ 2 = 2 * R ^ 2 * max 1 (Real.log (3 * K₂ / δ)) := Real.sq_sqrt (by positivity)
  have hM : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have htail_le : (K₂ / 2) * Real.exp (-(M ^ 2) / (2 * R ^ 2)) ≤ δ / 6 := by
    have h1 : Real.log (3 * K₂ / δ) ≤ M ^ 2 / (2 * R ^ 2) := by
      rw [hM2, mul_div_cancel_left₀ _ (by positivity : (2 * R ^ 2 : ℝ) ≠ 0)]; exact le_max_right _ _
    have h2 : Real.exp (-(M ^ 2) / (2 * R ^ 2)) ≤ δ / (3 * K₂) := by
      rw [neg_div, Real.exp_neg]
      exact (inv_anti₀ (by positivity)
        ((Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr h1))).trans_eq
        (inv_div _ _)
    calc (K₂ / 2) * Real.exp (-(M ^ 2) / (2 * R ^ 2))
        ≤ (K₂ / 2) * (δ / (3 * K₂)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ / 6 := by field_simp [hK₂_pos.ne']; ring
  let B₁ : ℝ := 32 * lam * M ^ 4 + 8 * A * M ^ 2 + 1
  let L₁ : ℝ := 160 * lam * M ^ 3 + 12 * |μ_c| * M ^ 2 + 36 * A * M + 1
  have hB₁ : 1 ≤ B₁ := by
    have : 0 ≤ 32 * lam * M ^ 4 + 8 * A * M ^ 2 := by positivity
    dsimp only [B₁]; linarith
  obtain ⟨C₁, hC₁, c₁, hc₁, hconc₁⟩ := uniform_lipschitz_subexp_concentration hR hB₁
    (by positivity : 0 < L₁) (by positivity : 0 < δ / 6)
  let δ₂ : ℝ := δ / (3 * (lam + A + 1) * (R ^ 2 + 1))
  obtain ⟨C₂, hC₂, hconc₂⟩ := spectralInitMatrix_opNorm_concentration_prob_m (δ :=
    δ₂) (by positivity)
  let δ₃ : ℝ := δ / (3 * (|μ_c| + 1))
  obtain ⟨C₃, hC₃, hconc₃⟩ := linear_cubic_term_concentration hR (by positivity : 0 < δ₃)
  refine ⟨max (max (4 * C₁) (4 * C₂)) C₃, by positivity, 4 / c₁ + 9, by positivity,
    fun {n m} hn hm hCm {x_s} hxs ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  have hlogn_nn : 0 ≤ Real.log n := (half_lt_log_of_two_le hn).le.trans' (by norm_num)
  have hC₁m : C₁ * (n : ℝ) * Real.log n ≤ (m : ℝ) := scale_nlog3_to_nlog hC₁.le hn <|
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (Nat.cast_nonneg _)) (by positivity)).trans hCm
  have hC₂m : C₂ * (n : ℝ) * Real.log n ≤ (m : ℝ) := scale_nlog3_to_nlog hC₂.le hn <|
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (Nat.cast_nonneg _)) (by positivity)).trans hCm
  have hC₃m : C₃ * (n : ℝ) * (Real.log n) ^ 3 ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Nat.cast_nonneg _)) (by positivity)).trans hCm
  let G : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ := fun x z ↦
    phaseCutoff M (‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2) *
      (lam * ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 4 +
        μ_c * ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2 *
          (star ⟪WithLp.toLp 2 z, x_s⟫_ℂ * ⟪WithLp.toLp 2 z, x⟫_ℂ).re +
        A * ‖⟪WithLp.toLp 2 z, x_s⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2)
  have hG_cont (x : EuclideanSpace ℂ (Fin n)) : Continuous (G x) := by
    dsimp only [G]; exact (continuous_phaseCutoff_inner M x).mul (by fun_prop)
  have hE1 := hconc₁ hn hm hC₁m (⊤ : Submodule ℝ (EuclideanSpace ℂ (Fin n))) hxs G
    (fun x _ _ ↦ (hG_cont x).aestronglyMeasurable)
    (fun x _ _ z ↦ by
      rw [norm_inner_symm x_s (WithLp.toLp 2 z)]
      exact (linearComb_cutoff_lipschitz (μ_c := μ_c) hlam hM ⟪WithLp.toLp 2 z, x_s⟫_ℂ).1
        ⟪WithLp.toLp 2 z, x⟫_ℂ)
    (fun x₁ _ _ x₂ _ _ z ↦ by
      dsimp only [G]
      rw [norm_inner_symm x_s (WithLp.toLp 2 z), norm_inner_symm (x₁ - x₂) (WithLp.toLp 2 z),
        inner_sub_right]
      exact (linearComb_cutoff_lipschitz (μ_c := μ_c) hlam hM ⟪WithLp.toLp 2 z, x_s⟫_ℂ).2
        ⟪WithLp.toLp 2 z, x₁⟫_ℂ ⟪WithLp.toLp 2 z, x₂⟫_ℂ)
  have hE2 := hconc₂ hn hm hC₂m hxs
  have hB3 := hconc₃ hn hm hC₃m hxs
  set E1 : Set (Fin m → Fin n → ℂ) := {w | ∀ x ∈ (⊤ : Submodule ℝ _), ‖x‖ ≤ R →
    |(1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) - ∫ z, G x z ∂μ| ≤ δ / 6}
  set E2 : Set (Fin m → Fin n → ℂ) := {w | ∀ y : EuclideanSpace ℂ (Fin n),
    |(1 / (m : ℝ)) * ∑ k : Fin m,
        ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 (w k), y⟫_ℂ‖ ^ 2 -
      (‖y‖ ^ 2 + ‖⟪x_s, y⟫_ℂ‖ ^ 2)| ≤ δ₂ * ‖y‖ ^ 2}
  set B3 : Set (Fin m → Fin n → ℂ) := {w | ¬ ∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ ≤ R →
    |(1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖ ^ 2 *
        (star ⟪WithLp.toLp 2 (w k), x_s⟫_ℂ * ⟪WithLp.toLp 2 (w k), x⟫_ℂ).re -
      2 * (⟪x_s, x⟫_ℂ).re| ≤ δ₃}
  have hB1 : P.real E1ᶜ ≤ (4 / c₁ + 3) / (m : ℝ) :=
    (measureReal_compl_le_of_isClosed P (isClosed_uniform_subexp_event G hG_cont) hE1).trans
      (four_exp_add_three_div_sq_le hc₁ hm)
  have hB2 : P.real E2ᶜ ≤ 3 / (m : ℝ) :=
    (measureReal_compl_le_of_isClosed P (isClosed_spectralInit_event x_s δ₂) hE2).trans
      (div_sq_le_div (by norm_num) hm)
  have hBall : P.real (E1ᶜ ∪ (E2ᶜ ∪ B3)) ≤ (4 / c₁ + 9) / (m : ℝ) := by
    have h1 := measureReal_union_le (μ := P) E1ᶜ (E2ᶜ ∪ B3)
    have h2 := measureReal_union_le (μ := P) E2ᶜ B3
    linarith [show (4 / c₁ + 3) / (m : ℝ) + (3 / (m : ℝ) + 3 / (m : ℝ)) =
      (4 / c₁ + 9) / (m : ℝ) by ring]
  refine measureReal_univ_sub_le_of_union P (fun w ↦ ?_) hBall
  by_cases hw : w ∈ E1ᶜ ∪ (E2ᶜ ∪ B3)
  · exact Or.inr hw
  · left
    have hw1 : w ∈ E1 := by by_contra h; exact hw (Or.inl h)
    have hw2 : w ∈ E2 := by by_contra h; exact hw (Or.inr (Or.inl h))
    have hw3 : w ∉ B3 := fun h ↦ hw (Or.inr (Or.inr h))
    simp only [B3, Set.mem_ofPred_eq, not_not] at hw3
    intro x hxR; dsimp only
    let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
    have hexp := re_inner_linearComb_phaseQuarticGrad_eq v x_s x lam μ_c
    have hpt_G : (1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) ≤
        (1 / (m : ℝ)) * ∑ k : Fin m,
            (lam * ‖⟪v k, x⟫_ℂ‖ ^ 4 +
              μ_c * ‖⟪v k, x⟫_ℂ‖ ^ 2 * (star ⟪v k, x_s⟫_ℂ * ⟪v k, x⟫_ℂ).re) +
          A * ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2) := by
      have h1 : (1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) ≤
          (1 / (m : ℝ)) * ∑ k : Fin m, (lam * ‖⟪v k, x⟫_ℂ‖ ^ 4 +
            μ_c * ‖⟪v k, x⟫_ℂ‖ ^ 2 * (star ⟪v k, x_s⟫_ℂ * ⟪v k, x⟫_ℂ).re +
            A * ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          mul_le_of_le_one_left (linearComb_quad_bounds (μ_c := μ_c) hlam _ _).1
            (phaseCutoff_le_one _ _)) (by positivity)
      refine h1.trans_eq ?_
      rw [Finset.sum_add_distrib, show ∑ k : Fin m, A * ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2 =
        A * ∑ k : Fin m, ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]; ring
    have ht1_emp : ∫ z, G x z ∂μ - δ / 6 ≤ (1 / (m : ℝ)) * ∑ k : Fin m, G x (w k) := by
      linarith [(abs_le.mp (hw1 x trivial hxR)).1]
    have ht1_int := linearComb_cutoff_integral_ge (μ_c := μ_c) hlam hR hM hxs hxR
    have ht2_bd : (1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2 ≤
        (‖x‖ ^ 2 + ‖⟪x_s, x⟫_ℂ‖ ^ 2) + δ₂ * ‖x‖ ^ 2 := by linarith [(abs_le.mp (hw2 x)).2]
    have ht2_err : (lam + A) * (δ₂ * ‖x‖ ^ 2) ≤ δ / 3 := by
      have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 + 1 := by linarith [pow_le_pow_left₀ (norm_nonneg _) hxR 2]
      exact (mul_le_mul (by linarith : lam + A ≤ lam + A + 1)
        (mul_le_mul_of_nonneg_left hx2 (by positivity)) (by positivity) (by positivity)).trans_eq
        (by dsimp only [δ₂]; field_simp [show lam + A + 1 ≠ 0 by positivity,
          show R ^ 2 + 1 ≠ 0 by positivity])
    have ht2_mul : (lam + A) *
          ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2) ≤
        (lam + A) * (‖x‖ ^ 2 + ‖⟪x_s, x⟫_ℂ‖ ^ 2) + δ / 3 := by
      linarith only [mul_le_mul_of_nonneg_left ht2_bd (by positivity : 0 ≤ lam + A), ht2_err]
    have ht3_err : |μ_c * ((1 / (m : ℝ)) * ∑ k : Fin m,
          ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * (star ⟪v k, x_s⟫_ℂ * ⟪v k, x⟫_ℂ).re -
        2 * (⟪x_s, x⟫_ℂ).re)| ≤ δ / 3 := by
      rw [abs_mul]
      exact ((mul_le_mul_of_nonneg_left (hw3 x hxR) (abs_nonneg μ_c)).trans
        (mul_le_mul_of_nonneg_right (by linarith : |μ_c| ≤ |μ_c| + 1) (by positivity))).trans_eq
        (by dsimp only [δ₃]; field_simp [show |μ_c| + 1 ≠ 0 by positivity])
    have ht3_le : μ_c * ((1 / (m : ℝ)) * ∑ k : Fin m,
          ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * (star ⟪v k, x_s⟫_ℂ * ⟪v k, x⟫_ℂ).re) ≤
        2 * μ_c * (⟪x_s, x⟫_ℂ).re + δ / 3 := by linarith [(abs_le.mp ht3_err).2]
    linarith only [hexp, hpt_G, ht1_emp, ht1_int, htail_le, ht2_mul, ht3_le]

/-! ### 3. Large-Norm Radial Monotonicity -/

private lemma radial_grad_pos_failure_le :
    ∃ C > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
        ∀ {x_s : EuclideanSpace ℂ (Fin n)}, ‖x_s‖ = 1 →
          ∃ B : Set (Fin m → Fin n → ℂ),
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real B ≤
              C_prob / (m : ℝ) ∧
            ∀ w, w ∉ B →
              let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
              let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
              ∀ x : EuclideanSpace ℂ (Fin n), (21 / 20 : ℝ) < ‖x‖ →
                0 < (⟪x, phaseQuarticGrad v b x⟫_ℂ).re := by
  obtain ⟨C₁, hC₁, c₁, hc₁, hconc₁⟩ := uniform_lipschitz_subexp_concentration
    (R := 1) (B := 20001) (L := 20001) (ε := 1 / 50)
    zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hconc₂⟩ := spectralInitMatrix_opNorm_concentration_prob_m
    (δ := 1 / 100) (by norm_num)
  refine ⟨max C₁ C₂, by positivity, 4 / c₁ + 6, by positivity,
    fun {n m} hn hm hCm {x_s} hxs ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  have hlogn_nn : 0 ≤ Real.log n := (half_lt_log_of_two_le hn).le.trans' (by norm_num)
  have hC₁m : C₁ * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
      (Nat.cast_nonneg _)) hlogn_nn).trans hCm
  have hC₂m : C₂ * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
      (Nat.cast_nonneg _)) hlogn_nn).trans hCm
  let G : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ := fun u z ↦
    phaseCutoff 5 (‖⟪WithLp.toLp 2 z, u⟫_ℂ‖ ^ 2) * ‖⟪WithLp.toLp 2 z, u⟫_ℂ‖ ^ 4
  have hG_cont (u : EuclideanSpace ℂ (Fin n)) : Continuous (G u) := by
    dsimp only [G]; exact (continuous_phaseCutoff_inner 5 u).mul (by fun_prop)
  have hE1 := hconc₁ hn hm hC₁m (⊤ : Submodule ℝ (EuclideanSpace ℂ (Fin n))) hxs G
    (fun u _ _ ↦ (hG_cont u).aestronglyMeasurable)
    (fun u _ _ z ↦ by
      have h := (linearComb_cutoff_lipschitz (lam := 1) (μ_c := 0) (M := 5)
        zero_lt_one (by norm_num) 0).1 ⟪WithLp.toLp 2 z, u⟫_ℂ
      simp only [one_mul, zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, norm_zero]
        at h
      have hsq : 0 ≤ ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := sq_nonneg _
      dsimp only [G]; nlinarith only [h, hsq])
    (fun u₁ _ _ u₂ _ _ z ↦ by
      have h := (linearComb_cutoff_lipschitz (lam := 1) (μ_c := 0) (M := 5)
        zero_lt_one (by norm_num) 0).2 ⟪WithLp.toLp 2 z, u₁⟫_ℂ ⟪WithLp.toLp 2 z, u₂⟫_ℂ
      simp only [one_mul, zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, norm_zero,
        abs_zero, ← inner_sub_right, norm_inner_symm (WithLp.toLp 2 z) (u₁ - u₂)] at h
      have hsq : 0 ≤ ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := sq_nonneg _
      have hnd : 0 ≤ ‖⟪u₁ - u₂, WithLp.toLp 2 z⟫_ℂ‖ := norm_nonneg _
      dsimp only [G]; nlinarith only [h, hsq, hnd])
  have hE2 := hconc₂ hn hm hC₂m hxs
  set E1 : Set (Fin m → Fin n → ℂ) := {w | ∀ u ∈ (⊤ : Submodule ℝ _), ‖u‖ ≤ 1 →
    |(1 / (m : ℝ)) * ∑ k : Fin m, G u (w k) - ∫ z, G u z ∂μ| ≤ 1 / 50}
  set E2 : Set (Fin m → Fin n → ℂ) := {w | ∀ y : EuclideanSpace ℂ (Fin n),
    |(1 / (m : ℝ)) * ∑ k : Fin m,
        ‖⟪WithLp.toLp 2 (w k), x_s⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 (w k), y⟫_ℂ‖ ^ 2 -
      (‖y‖ ^ 2 + ‖⟪x_s, y⟫_ℂ‖ ^ 2)| ≤ (1 / 100 : ℝ) * ‖y‖ ^ 2}
  refine ⟨E1ᶜ ∪ E2ᶜ, ?_, fun w hw ↦ ?_⟩
  · have hB1 := (measureReal_compl_le_of_isClosed P (isClosed_uniform_subexp_event G hG_cont)
      hE1).trans (four_exp_add_three_div_sq_le hc₁ hm)
    have hB2 := (measureReal_compl_le_of_isClosed P (isClosed_spectralInit_event x_s (1 / 100))
      hE2).trans (div_sq_le_div (by norm_num) hm)
    exact (measureReal_union_le _ _).trans ((add_le_add hB1 hB2).trans_eq (by ring))
  · have hw1 : w ∈ E1 := by by_contra h; exact hw (Or.inl h)
    have hw2 : w ∈ E2 := by by_contra h; exact hw (Or.inr h)
    dsimp only; intro x hx
    let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
    have hxn_pos : 0 < ‖x‖ := lt_trans (by norm_num) hx
    let u : EuclideanSpace ℂ (Fin n) := (‖x‖⁻¹ : ℝ) • x
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn_pos.le),
        inv_mul_cancel₀ hxn_pos.ne']
    have hint_ge : (198 / 100 : ℝ) ≤ ∫ z, G u z ∂μ := by
      have h := linearComb_cutoff_integral_ge (lam := 1) (μ_c := 0) (R := 1) (M := 5)
        zero_lt_one zero_lt_one (by norm_num) hxs hu.le
      simp only [one_mul, zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, one_pow,
        hu] at h
      have he12 : (10000 : ℝ) ≤ Real.exp (25 / 2 : ℝ) :=
        ((by norm_num : (10000 : ℝ) ≤ (27 / 10 : ℝ) ^ 12).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12)).trans <|
          (by rw [← Real.exp_nat_mul]; norm_num : Real.exp 1 ^ 12 = Real.exp 12).trans_le
            (Real.exp_le_exp.mpr (by norm_num))
      have hexp_le : Real.exp (-(5 : ℝ) ^ 2 / (2 * 1)) ≤ 1 / 10000 := by
        rw [show -(5 : ℝ) ^ 2 / (2 * 1) = -(25 / 2 : ℝ) by norm_num, Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) he12
      linarith [mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ (1 + 192 + 0) / 2)]
    have h4_ge : (196 / 100 : ℝ) ≤ (1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, u⟫_ℂ‖ ^ 4 := by
      have hcut_le : (1 / (m : ℝ)) * ∑ k : Fin m, G u (w k) ≤
          (1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, u⟫_ℂ‖ ^ 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          mul_le_of_le_one_left (by positivity) (phaseCutoff_le_one _ _)) (by positivity)
      linarith only [hcut_le, (abs_le.mp (hw1 u trivial hu.le)).1, hint_ge]
    have h2_le : (1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, u⟫_ℂ‖ ^ 2 ≤
        201 / 100 := by
      have h1 := (abs_le.mp (hw2 u)).2; rw [hu] at h1
      have hcs : ‖⟪x_s, u⟫_ℂ‖ ^ 2 ≤ 1 := by
        nlinarith only [(norm_inner_le_norm (𝕜 := ℂ) x_s u).trans_eq (by rw [hxs, hu, mul_one]),
          norm_nonneg ⟪x_s, u⟫_ℂ]
      linarith only [h1, hcs]
    have hsc (k : Fin m) : ‖⟪v k, x⟫_ℂ‖ = ‖x‖ * ‖⟪v k, u⟫_ℂ‖ := by
      conv_lhs => rw [show x =
        ‖x‖ • u by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hxn_pos.ne',
        one_smul]]
      rw [inner_smul_right_eq_smul, norm_smul, Real.norm_of_nonneg hxn_pos.le]
    have hexp : (⟪x, phaseQuarticGrad v (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖) x⟫_ℂ).re =
        ‖x‖ ^ 4 * ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, u⟫_ℂ‖ ^ 4) -
          ‖x‖ ^ 2 * ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, u⟫_ℂ‖ ^ 2) := by
      have h0 := re_inner_linearComb_phaseQuarticGrad_eq v x_s x 1 0
      simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero] at h0; rw [h0]
      rw [show ∑ k : Fin m, ‖⟪v k, x⟫_ℂ‖ ^ 4 = ‖x‖ ^ 4 * ∑ k : Fin m, ‖⟪v k, u⟫_ℂ‖ ^ 4 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hsc k, mul_pow],
        show ∑ k : Fin m, ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, x⟫_ℂ‖ ^ 2 =
          ‖x‖ ^ 2 * ∑ k : Fin m, ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, u⟫_ℂ‖ ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hsc k, mul_pow]; ring]
      ring
    rw [hexp]
    have h4 : (196 / 100 : ℝ) * (‖x‖ ^ 2) ^ 2 ≤
        ‖x‖ ^ 4 * ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, u⟫_ℂ‖ ^ 4) := by
      linarith only [mul_le_mul_of_nonneg_left h4_ge (by positivity : 0 ≤ ‖x‖ ^ 4),
        show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring]
    have h2 : ‖x‖ ^ 2 * ((1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪v k, x_s⟫_ℂ‖ ^ 2 * ‖⟪v k, u⟫_ℂ‖ ^ 2) ≤
        (201 / 100 : ℝ) * ‖x‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left h2_le (sq_nonneg ‖x‖)).trans_eq (by ring)
    nlinarith only [show (441 / 400 : ℝ) < ‖x‖ ^ 2 by nlinarith only [hx], h4, h2]

/-- High-probability strict positivity of the radial directional derivative
`Re ⟪x, phaseQuarticGrad v b x⟫_ℂ` outside the ball `‖x‖ ≤ 21 / 20` at `m ≥ C n log n` (`n ≥ 2`). -/
theorem radial_grad_pos_of_large_norm :
    ∃ C > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
        ∀ {x_s : EuclideanSpace ℂ (Fin n)}, ‖x_s‖ = 1 →
          1 - C_prob / (m : ℝ) ≤
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ |
                let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
                let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
                ∀ x : EuclideanSpace ℂ (Fin n), (21 / 20 : ℝ) < ‖x‖ →
                  0 < (⟪x, phaseQuarticGrad v b x⟫_ℂ).re} := by
  obtain ⟨C, hC, C_prob, hC_prob, hfail⟩ := radial_grad_pos_failure_le
  refine ⟨C, hC, C_prob, hC_prob, fun {n m} hn hm hCm {x_s} hxs ↦ ?_⟩
  obtain ⟨B, hB, hgood⟩ := hfail hn hm hCm hxs
  exact measureReal_univ_sub_le_of_union _ (fun w ↦ by
    by_cases hw : w ∈ B; · exact Or.inr hw
    · exact Or.inl (hgood w hw)) hB

/-! ### 4. Explicit Negative Curvature Near the Origin and Global Benign Landscape -/

private lemma hessian_xs_quad_integral {n : ℕ} {x_s x : EuclideanSpace ℂ (Fin n)}
    (hxs : ‖x_s‖ = 1) :
    let F_h : (Fin n → ℂ) → ℝ := fun z ↦
      (1 / 6 : ℝ) * (4 * ((star ⟪WithLp.toLp 2 z, x⟫_ℂ * ⟪WithLp.toLp 2 z, x_s⟫_ℂ).re) ^ 2 +
        2 * ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 z, x_s⟫_ℂ‖ ^ 2)
    Integrable F_h (properComplexGaussianMeasure (0 : Fin n → ℂ) 1) ∧
    ∫ z, F_h z ∂properComplexGaussianMeasure (0 : Fin n → ℂ) 1 =
      (2 / 3 : ℝ) * ‖x‖ ^ 2 + (4 / 3 : ℝ) * ((⟪x_s, x⟫_ℂ).re) ^ 2 := by
  intro F_h
  have hF_eq : F_h = fun z ↦
      (1 / 3 : ℝ) * (⟪x, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ *
          ⟪x, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ).re +
        (2 / 3 : ℝ) * (⟪x, WithLp.toLp 2 z⟫_ℂ * star ⟪x, WithLp.toLp 2 z⟫_ℂ *
          ⟪x_s, WithLp.toLp 2 z⟫_ℂ * star ⟪x_s, WithLp.toLp 2 z⟫_ℂ).re := funext fun z ↦ by
    dsimp only [F_h]
    rw [norm_inner_symm (WithLp.toLp 2 z) x, norm_inner_symm (WithLp.toLp 2 z) x_s,
      show ⟪WithLp.toLp 2 z, x⟫_ℂ = star ⟪x, WithLp.toLp 2 z⟫_ℂ from
        (inner_conj_symm _ _).symm,
      show ⟪WithLp.toLp 2 z, x_s⟫_ℂ = star ⟪x_s, WithLp.toLp 2 z⟫_ℂ from
        (inner_conj_symm _ _).symm, star_star]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hi1 := integrable_and_integral_re_four_inner x x_s x x_s
  have hi2 := integrable_and_integral_re_four_inner x x x_s x_s
  rw [hF_eq]
  refine ⟨(hi1.1.const_mul _).add (hi2.1.const_mul _), ?_⟩
  rw [integral_add (hi1.1.const_mul _) (hi2.1.const_mul _), integral_const_mul, integral_const_mul,
    hi1.2, hi2.2]
  have hxx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp
  have hxsxs : ⟪x_s, x_s⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hxs]; simp
  have hconj : ⟪x, x_s⟫_ℂ = (starRingEnd ℂ) ⟪x_s, x⟫_ℂ := (inner_conj_symm x x_s).symm
  rw [hxx, hxsxs, hconj]
  simp only [mul_one, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.conj_re, Complex.conj_im]; ring

private lemma small_region_hessian_failure_le :
    ∃ C > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m → C * (n : ℝ) * Real.log n ≤ (m : ℝ) →
        ∀ {x_s : EuclideanSpace ℂ (Fin n)}, ‖x_s‖ = 1 →
          ∃ B : Set (Fin m → Fin n → ℂ),
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real B ≤
              C_prob / (m : ℝ) ∧
            ∀ w, w ∉ B →
              let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
              let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
              ∀ x : EuclideanSpace ℂ (Fin n), ‖⟪x_s, x⟫_ℂ‖ ≤ 1 / 20 → ‖x‖ ≤ 19 / 20 →
                secondDeriv (phaseQuarticLoss v b) x x_s < 0 := by
  obtain ⟨C₀, hC₀, hconc⟩ := pow4_net_concentration_pi (k_log := 1) (k_net := 1)
    le_rfl (by norm_num) le_rfl (by norm_num) (a₀ := 1) zero_le_one
    (ε := 1 / 120) (by norm_num) (by norm_num)
  refine ⟨max C₀ 486, by positivity, 9603, by positivity, fun {n m} hn hm hCm {x_s} hxs ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  have hlogn := half_lt_log_of_two_le hn
  have hC₀m : C₀ * (n : ℝ) * Real.log n ^ (2 * 1 - 1) ≤ (m : ℝ) := by
    simpa using (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C₀ 486)
      (Nat.cast_nonneg _)) (by linarith)).trans hCm
  have h486m : 486 * (n : ℝ) * Real.log n ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C₀ 486)
      (Nat.cast_nonneg _)) (by linarith)).trans hCm
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm243 : (243 : ℝ) ≤ m := by
    have hprod : (1 : ℝ) ≤ (n : ℝ) * Real.log n := by nlinarith only [hn2, hlogn]
    linarith only [h486m, hprod]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨N, hN_mem, hN_cov, hN_card⟩ :=
    exists_quarter_net_complex_submodule (⊤ : Submodule ℝ (EuclideanSpace ℂ (Fin n)))
  let F_h : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ) → ℝ := fun x z ↦
    (1 / 6 : ℝ) * (4 * ((star ⟪WithLp.toLp 2 z, x⟫_ℂ * ⟪WithLp.toLp 2 z, x_s⟫_ℂ).re) ^ 2 +
      2 * ‖⟪WithLp.toLp 2 z, x⟫_ℂ‖ ^ 2 * ‖⟪WithLp.toLp 2 z, x_s⟫_ℂ‖ ^ 2)
  let mean_h : EuclideanSpace ℂ (Fin n) → ℝ := fun x ↦
    (2 / 3 : ℝ) * ‖x‖ ^ 2 + (4 / 3 : ℝ) * ((⟪x_s, x⟫_ℂ).re) ^ 2
  have hFh_le (y : EuclideanSpace ℂ (Fin n)) (z : Fin n → ℂ) :
      0 ≤ F_h y z ∧ F_h y z ≤ ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 * ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by
    have hre2 : ((star ⟪WithLp.toLp 2 z, y⟫_ℂ * ⟪WithLp.toLp 2 z, x_s⟫_ℂ).re) ^ 2 ≤
        ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 * ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 := by
      rw [← sq_abs]
      have h1 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_re_star_mul_le ⟪WithLp.toLp 2 z, y⟫_ℂ ⟪WithLp.toLp 2 z, x_s⟫_ℂ) 2
      rw [mul_pow, norm_inner_symm (WithLp.toLp 2 z) y, norm_inner_symm (WithLp.toLp 2 z) x_s] at h1
      linarith only [h1]
    dsimp only [F_h]
    rw [norm_inner_symm (WithLp.toLp 2 z) y, norm_inner_symm (WithLp.toLp 2 z) x_s]
    exact ⟨by positivity, by linarith only [hre2]⟩
  have hmean_bd (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ N) : |mean_h y| ≤ 4 := by
    have hyn := (hN_mem y hy).2
    have hcs : |(⟪x_s, y⟫_ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm (𝕜 := ℂ) x_s y).trans (by rw [hxs, one_mul]; exact hyn))
    rw [abs_of_nonneg (by dsimp [mean_h]; positivity)]
    dsimp only [mean_h]
    have h1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith only [hyn, norm_nonneg y]
    have h2 : ((⟪x_s, y⟫_ℂ).re) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith only [hcs, abs_nonneg (⟪x_s, y⟫_ℂ).re]
    linarith only [h1, h2]
  have hFh_sq (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N) (z : Fin n → ℂ) :
      (F_h y z) ^ 2 ≤ 1 * ((‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4 +
        (‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 4) := by
    have hb := hFh_le y z
    set a := ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2; set b := ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2
    have hsq : (F_h y z) ^ 2 ≤ a ^ 2 * b ^ 2 :=
      (pow_le_pow_left₀ hb.1 hb.2 2).trans_eq (mul_pow a b 2)
    have ha : 0 ≤ a := sq_nonneg _; have hb' : 0 ≤ b := sq_nonneg _
    rw [one_mul]; nlinarith only [hsq, sq_nonneg (a ^ 2 - b ^ 2), pow_nonneg ha 4, pow_nonneg hb' 4]
  have hFh_trunc (τ' : ℝ) (hτ' : 10 ≤ τ') (y : EuclideanSpace ℂ (Fin n)) (_ : y ∈ N)
      (z : Fin n → ℂ) (hz : ‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 ≤ τ') :
      |F_h y z| ≤ τ' ^ 1 * (1 / 2 + ‖⟪y, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) := by
    have hb := hFh_le y z
    rw [abs_of_nonneg hb.1, pow_one]
    linarith only [hb.2.trans (mul_le_mul_of_nonneg_right hz (sq_nonneg _)), hτ']
  let E_trunc : Set (Fin m → Fin n → ℂ) :=
    {w | ∀ r : Fin m, ‖⟪x_s, WithLp.toLp 2 (w r)⟫_ℂ‖ ^ 2 ≤
      max ((((1 : ℕ) : ℝ) + 1) * Real.log m) 10}
  have hnet_fail := hconc hn hm hC₀m hxs (fun y hy ↦ (hN_mem y hy).2) hN_card F_h mean_h
    (fun y _ ↦ (hessian_xs_quad_integral (x := y) hxs).1)
    (fun y _ ↦ (hessian_xs_quad_integral (x := y) hxs).2) hmean_bd hFh_sq hFh_trunc
  rw [pow_one] at hnet_fail
  have htrunc_fail : P.real E_truncᶜ ≤ 1 / (m : ℝ) :=
    trunc_compl_le_inv_m (by exact_mod_cast hm243) hxs
  have h2 := norm_inner_even_pow_gaussian hxs 2
  have h4 := norm_inner_even_pow_gaussian hxs 4
  have hf2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hf4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf2] at h2; rw [hf4] at h4
  let B₀ : Set (Fin m → Fin n → ℂ) := {w |
    (1 / 20 : ℝ) ≤ |(1 / (m : ℝ)) * ∑ k : Fin m, (‖⟪x_s, WithLp.toLp 2 (w k)⟫_ℂ‖ ^ 2) ^ 2 - 2|}
  have hB₀ : P.real B₀ ≤ 9600 / (m : ℝ) := by
    have hcheb := chebyshev_avg_pi μ hm (f := fun z : Fin n → ℂ ↦
        (‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2)
      (by fun_prop : Continuous fun z : Fin n → ℂ ↦
        (‖⟪x_s, WithLp.toLp 2 z⟫_ℂ‖ ^ 2) ^ 2).aestronglyMeasurable
      (by simpa [← pow_mul] using h4.1) (ε := 1 / 20) (by norm_num)
    rw [h2.2] at hcheb
    refine hcheb.trans_eq ?_
    rw [show ∫ a : Fin n → ℂ, ((‖⟪x_s, WithLp.toLp 2 a⟫_ℂ‖ ^ 2) ^ 2) ^ 2 ∂μ = 24 by
      simpa [← pow_mul] using h4.2]
    field_simp [hm_pos.ne']; ring
  let B₁ : Set (Fin m → Fin n → ℂ) :=
    {w | w ∈ E_trunc ∧ ∃ y ∈ N, 1 / 120 ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, F_h y (w r) - mean_h y|}
  have hB₁ : P.real B₁ ≤ 2 / (m : ℝ) := hnet_fail
  refine ⟨B₀ ∪ (E_truncᶜ ∪ B₁), ?_, fun w hw ↦ ?_⟩
  · have h1 := measureReal_union_le (μ := P) B₀ (E_truncᶜ ∪ B₁)
    have h2' := measureReal_union_le (μ := P) E_truncᶜ B₁
    linarith [show 9600 / (m : ℝ) + (1 / (m : ℝ) + 2 / (m : ℝ)) = 9603 / (m : ℝ) by ring]
  · dsimp only
    let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
    let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
    have hnet_ok : ∀ y ∈ N, |(1 / (m : ℝ)) * ∑ r : Fin m, F_h y (w r) - mean_h y| ≤ 1 / 120 := by
      intro y hy; by_contra hgt; push Not at hgt
      by_cases hEt : w ∈ E_trunc
      · exact hw (Or.inr (Or.inr ⟨hEt, y, hy, hgt.le⟩))
      · exact hw (Or.inr (Or.inl hEt))
    have hg4_ok : 39 / 20 ≤ (1 / (m : ℝ)) * ∑ k : Fin m, (‖⟪x_s, v k⟫_ℂ‖ ^ 2) ^ 2 := by
      have hnotB₀ : w ∉ B₀ := fun h ↦ hw (Or.inl h)
      simp only [B₀, Set.mem_ofPred_eq, not_le] at hnotB₀
      linarith [(abs_lt.mp hnotB₀).1]
    let T (k : Fin m) (u₁ u₂ : EuclideanSpace ℂ (Fin n)) : ℝ :=
      (1 / 6 : ℝ) * (4 * (star ⟪v k, u₁⟫_ℂ * ⟪v k, x_s⟫_ℂ).re *
          (star ⟪v k, u₂⟫_ℂ * ⟪v k, x_s⟫_ℂ).re +
        2 * (star ⟪v k, u₁⟫_ℂ * ⟪v k, u₂⟫_ℂ).re * ‖⟪v k, x_s⟫_ℂ‖ ^ 2)
    let Bform (u₁ u₂ : EuclideanSpace ℂ (Fin n)) : ℝ :=
      (1 / (m : ℝ)) * ∑ k : Fin m, T k u₁ u₂ -
        ((2 / 3 : ℝ) * (⟪u₁, u₂⟫_ℂ).re + (4 / 3 : ℝ) * (⟪x_s, u₁⟫_ℂ).re * (⟪x_s, u₂⟫_ℂ).re)
    have hB_diag (u : EuclideanSpace ℂ (Fin n)) :
        Bform u u = (1 / (m : ℝ)) * ∑ k : Fin m, F_h u (w k) - mean_h u := by
      dsimp only [Bform, T, F_h, mean_h, v]; congr 1
      · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hst : (star ⟪WithLp.toLp 2 (w k), u⟫_ℂ * ⟪WithLp.toLp 2 (w k), u⟫_ℂ).re =
            ‖⟪WithLp.toLp 2 (w k), u⟫_ℂ‖ ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hst]; ring
      · rw [inner_self_eq_norm_sq_to_K]; simp only [sq]; simp; ring
    have hB_add_l (a b' c : EuclideanSpace ℂ (Fin n)) :
        Bform (a + b') c = Bform a c + Bform b' c := by
      dsimp only [Bform]
      have hterm (k : Fin m) : T k (a + b') c = T k a c + T k b' c := by
        dsimp only [T]; rw [inner_add_right, star_add, add_mul, add_mul, Complex.add_re,
          Complex.add_re]; ring
      simp_rw [hterm, Finset.sum_add_distrib, inner_add_left, inner_add_right, Complex.add_re]; ring
    have hB_symm (a b' : EuclideanSpace ℂ (Fin n)) : Bform a b' = Bform b' a := by
      dsimp only [Bform]; congr 1
      · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [T]
        have hre : (star ⟪v k, a⟫_ℂ * ⟪v k, b'⟫_ℂ).re = (star ⟪v k, b'⟫_ℂ * ⟪v k, a⟫_ℂ).re := by
          simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
        rw [hre]; ring
      · rw [show (⟪a, b'⟫_ℂ).re = (⟪b', a⟫_ℂ).re by rw [← inner_conj_symm b' a, Complex.conj_re]]
        ring
    have hB_smul_l (r : ℝ) (a b' : EuclideanSpace ℂ (Fin n)) : Bform (r • a) b' =
        r * Bform a b' := by
      dsimp only [Bform]
      have hterm (k : Fin m) : T k (r • a) b' = r * T k a b' := by
        dsimp only [T]; rw [inner_smul_right_eq_smul, Complex.real_smul, star_mul]
        simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      simp_rw [hterm, ← Finset.mul_sum, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
        Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hB_all := abs_symmBilin_le_two_mul_of_quarter_net hN_mem hN_cov (B := Bform)
      (by dsimp only [Bform, T]; fun_prop) (by simp [Bform, T])
      (fun u d ↦ by
        have h1 : Bform u u = Bform (u - d + d) u := by rw [sub_add_cancel]
        have h2 : Bform d u = Bform d (u - d + d) := by rw [sub_add_cancel]
        rw [h1, hB_add_l, h2, hB_symm d (u - d + d), hB_add_l, hB_symm (u - d) d]; ring)
      (fun a c ↦ by
        have h1 : Bform (a + c) (a + c) = Bform a a + 2 * Bform a c + Bform c c := by
          rw [hB_add_l, hB_symm a (a + c), hB_symm c (a + c), hB_add_l, hB_add_l, hB_symm c a]; ring
        have h2 : Bform (a - c) (a - c) = Bform a a - 2 * Bform a c + Bform c c := by
          rw [sub_eq_add_neg, show -c = (-1 : ℝ) • c by simp, hB_add_l, hB_smul_l,
            hB_symm a (a + (-1 : ℝ) • c), hB_symm c (a + (-1 : ℝ) • c), hB_add_l, hB_add_l,
            hB_smul_l, hB_smul_l, hB_symm c a]; ring
        linarith only [h1, h2])
      (fun r u₁ u₂ ↦ ⟨hB_smul_l r u₁ u₂, by rw [hB_symm u₁ (r • u₂), hB_smul_l, hB_symm]⟩)
      (fun y hy ↦ by rw [hB_diag]; exact hnet_ok y hy)
    intro x hx_in hx_norm
    have hBx := hB_all x trivial (by linarith)
    rw [hB_diag] at hBx
    have hquad_le : (1 / (m : ℝ)) * ∑ k : Fin m, F_h x (w k) ≤ mean_h x + 1 / 60 := by
      linarith [(abs_le.mp hBx).2]
    have hsd : secondDeriv (phaseQuarticLoss v b) x x_s =
        6 * ((1 / (m : ℝ)) * ∑ k : Fin m, F_h x (w k)) -
          2 * ((1 / (m : ℝ)) * ∑ k : Fin m, (‖⟪x_s, v k⟫_ℂ‖ ^ 2) ^ 2) := by
      rw [secondDeriv_phaseQuarticLoss]
      have hterm (k : Fin m) :
          4 * ((star ⟪v k, x⟫_ℂ * ⟪v k, x_s⟫_ℂ).re) ^ 2 +
            2 * (‖⟪v k, x⟫_ℂ‖ ^ 2 - (b k) ^ 2) * ‖⟪v k, x_s⟫_ℂ‖ ^ 2 =
          6 * F_h x (w k) - 2 * (‖⟪x_s, v k⟫_ℂ‖ ^ 2) ^ 2 := by
        dsimp only [F_h, b, v]; rw [norm_inner_symm (WithLp.toLp 2 (w k)) x_s]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hsd]
    have hre_sq : ((⟪x_s, x⟫_ℂ).re) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans hx_in) 2
    have hxn_sq : ‖x‖ ^ 2 ≤ (19 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
    dsimp only [mean_h] at hquad_le
    linarith only [hquad_le, hg4_ok, hre_sq, hxn_sq]

private lemma phase_rotate_critical_point {n m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin n)) (x_s x : EuclideanSpace ℂ (Fin n))
    (hgrad : fderiv ℝ (phaseQuarticLoss v (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖)) x = 0)
    (hhess : ∀ h : EuclideanSpace ℂ (Fin n),
      0 ≤ secondDeriv (phaseQuarticLoss v (fun k ↦ ‖⟪v k, x_s⟫_ℂ‖)) x h) :
    let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
    let e : ℂ := Complex.exp ((-(⟪x_s, x⟫_ℂ).arg : ℝ) * Complex.I)
    let x' : EuclideanSpace ℂ (Fin n) := e • x
    (⟪x_s, x'⟫_ℂ).re = ‖⟪x_s, x⟫_ℂ‖ ∧ ‖⟪x_s, x'⟫_ℂ‖ = (⟪x_s, x'⟫_ℂ).re ∧
      0 ≤ (⟪x_s, x'⟫_ℂ).re ∧ ‖x'‖ = ‖x‖ ∧ phaseDist x' x_s = phaseDist x x_s ∧
      phaseQuarticGrad v b x' = 0 ∧ 0 ≤ secondDeriv (phaseQuarticLoss v b) x' x_s := by
  intro b e x'
  have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I (-(⟪x_s, x⟫_ℂ).arg)
  have hinner : ⟪x_s, x'⟫_ℂ = (‖⟪x_s, x⟫_ℂ‖ : ℂ) := by
    dsimp only [x', e]; rw [inner_smul_right]
    conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I ⟪x_s, x⟫_ℂ]
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    calc (Complex.exp (((⟪x_s, x⟫_ℂ).arg : ℂ) * Complex.I))⁻¹ *
          ((‖⟪x_s, x⟫_ℂ‖ : ℂ) * Complex.exp (((⟪x_s, x⟫_ℂ).arg : ℂ) * Complex.I))
        = (‖⟪x_s, x⟫_ℂ‖ : ℂ) * ((Complex.exp (((⟪x_s, x⟫_ℂ).arg : ℂ) * Complex.I))⁻¹ *
            Complex.exp (((⟪x_s, x⟫_ℂ).arg : ℂ) * Complex.I)) := by ring
      _ = (‖⟪x_s, x⟫_ℂ‖ : ℂ) := by rw [inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
  have hre : (⟪x_s, x'⟫_ℂ).re = ‖⟪x_s, x⟫_ℂ‖ := by rw [hinner, Complex.ofReal_re]
  have hn_in : ‖⟪x_s, x'⟫_ℂ‖ = (⟪x_s, x'⟫_ℂ).re := by
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Complex.ofReal_re]
  have hxn : ‖x'‖ = ‖x‖ := by rw [norm_smul, he_norm, one_mul]
  have hpd : phaseDist x' x_s = phaseDist x x_s := by
    rw [phaseDist_eq_sqrt, phaseDist_eq_sqrt, hxn, norm_inner_symm x' x_s,
      norm_inner_symm x x_s, hn_in, hre]
  have hgx0 : phaseQuarticGrad v b x = 0 := by
    have h0 := congrArg (fun L ↦ L (phaseQuarticGrad v b x)) hgrad
    rw [zero_apply, fderiv_phaseQuarticLoss_apply, inner_self_eq_norm_sq_to_K] at h0
    have hre0 : ((RCLike.ofReal (K := ℂ) ‖phaseQuarticGrad v b x‖) ^ 2).re =
        ‖phaseQuarticGrad v b x‖ ^ 2 := by simp [sq]
    rw [hre0] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hgx' : phaseQuarticGrad v b x' = 0 := by
    have hrot : phaseQuarticGrad v b x' = e • phaseQuarticGrad v b x := by
      rw [phaseQuarticGrad_def, phaseQuarticGrad_def, smul_comm e (1 / (m : ℝ))]
      congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [x']
      rw [inner_smul_right, norm_mul, he_norm, one_mul, mul_smul,
        smul_comm (‖⟪v k, x⟫_ℂ‖ ^ 2 - b k ^ 2) e]
    rw [hrot, hgx0, smul_zero]
  have hsd : 0 ≤ secondDeriv (phaseQuarticLoss v b) x' x_s := by
    have hrot : secondDeriv (phaseQuarticLoss v b) x' x_s =
        secondDeriv (phaseQuarticLoss v b) x (star e • x_s) := by
      rw [secondDeriv_phaseQuarticLoss, secondDeriv_phaseQuarticLoss]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [x']
      rw [inner_smul_right, inner_smul_right, norm_mul, norm_mul, he_norm, norm_star, he_norm,
        one_mul, one_mul, star_mul, mul_assoc, mul_comm (star e) ⟪v k, x_s⟫_ℂ]
    rw [hrot]; exact hhess (star e • x_s)
  exact ⟨hre, hn_in, by linarith [norm_nonneg ⟪x_s, x⟫_ℂ], hxn, hpd, hgx', hsd⟩

private lemma landscape_algebraic_contradiction {r ρ : ℝ} (hr0 : 0 ≤ r) (hr2 : r ^ 2 ≤ ρ)
    (hnotZ1 : 1 / 20 < r ∨ (19 / 20 : ℝ) ^ 2 < ρ) (hdist : 1 / 64 < ρ + 1 - 2 * r)
    (he4 : 2 * ρ ^ 2 - ρ - r ^ 2 - 1 / 1000 ≤ 0)
    (he5 : 2 * ρ ^ 2 - ρ - r ^ 2 + 2 * r * (ρ - 1) - 1 / 1000 ≤ 0)
    (he6 : (1 / 5000 : ℝ) * (2 * ρ ^ 2 - ρ - r ^ 2) - 2 * r * (ρ - 1) - 1 / 20000 ≤ 0) :
    False := by
  by_cases hhi : 1002 / 1000 ≤ ρ
  · by_cases hr_half : r < 1 / 2
    · nlinarith only [hhi, hr0, hr_half, he4]
    · nlinarith only [hhi, hr0, hr2, hr_half, he5]
  · push Not at hhi
    by_cases hmid : 998 / 1000 ≤ ρ
    · have hr_ub : r < 9932 / 10000 := by linarith only [hhi, hdist]
      nlinarith only [hmid, hr0, hr_ub, he4]
    · push Not at hmid
      by_cases hr_sm : r ≤ 1 / 20
      · rcases hnotZ1 with h | h
        · linarith only [hr_sm, h]
        · nlinarith only [hr0, hr_sm, h, he4]
      · push Not at hr_sm
        have hmin : -(1 / 2 : ℝ) ≤ 2 * ρ ^ 2 - ρ - r ^ 2 := by
          nlinarith only [hr2, sq_nonneg (ρ - 1 / 2)]
        have hpos : (2 / 10000 : ℝ) < -2 * r * (ρ - 1) := by nlinarith only [hr_sm, hmid]
        linarith only [hmin, hpos, he6]

/-- Global benign landscape of the quartic phase retrieval objective outside the local
phase-aligned ball `phaseDist x x_s ≤ 1 / 8`: for `m ≥ C n (log n)³` (`n ≥ 2`), with probability
at least `1 - C_prob / m`, the measurement vectors span `ℂⁿ` and every second-order critical point
satisfies `phaseDist x x_s ≤ 1 / 8`. -/
theorem benign_landscape_outside_local_ball :
    ∃ C > 0, ∃ C_prob > 0,
      ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m → C * (n : ℝ) * (Real.log n) ^ 3 ≤ (m : ℝ) →
        ∀ {x_s : EuclideanSpace ℂ (Fin n)}, ‖x_s‖ = 1 →
          1 - C_prob / (m : ℝ) ≤
            (Measure.pi fun _ : Fin m ↦ properComplexGaussianMeasure (0 : Fin n → ℂ) 1).real
              {w : Fin m → Fin n → ℂ |
                let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
                let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
                Submodule.span ℂ (Set.range v) = ⊤ ∧
                  ∀ x : EuclideanSpace ℂ (Fin n),
                    fderiv ℝ (phaseQuarticLoss v b) x = 0 →
                    (∀ h : EuclideanSpace ℂ (Fin n),
                      0 ≤ secondDeriv (phaseQuarticLoss v b) x h) →
                    phaseDist x x_s ≤ 1 / 8} := by
  obtain ⟨C₁, hC₁, c₁, hc₁, hcov⟩ := sample_covariance_concentration
  obtain ⟨C₂, hC₂, P₂, hP₂, hhess⟩ := small_region_hessian_failure_le
  obtain ⟨C₃, hC₃, P₃, hP₃, hrad⟩ := radial_grad_pos_failure_le
  obtain ⟨C₄, hC₄, P₄, hP₄, hdir4⟩ := re_inner_linearComb_phaseQuarticGrad_lower_bound
    (lam := 1) (μ_c := 0) (R := 21 / 20) (δ := 1 / 1000) zero_lt_one (by norm_num) (by norm_num)
  obtain ⟨C₅, hC₅, P₅, hP₅, hdir5⟩ := re_inner_linearComb_phaseQuarticGrad_lower_bound
    (lam := 1) (μ_c := 1) (R := 21 / 20) (δ := 1 / 1000) zero_lt_one (by norm_num) (by norm_num)
  obtain ⟨C₆, hC₆, P₆, hP₆, hdir6⟩ := re_inner_linearComb_phaseQuarticGrad_lower_bound
    (lam := 1 / 5000) (μ_c := -1) (R := 21 / 20) (δ := 1 / 20000)
    (by norm_num) (by norm_num) (by norm_num)
  let C_all : ℝ := max (max (8 * C₁) (max (4 * C₂) (4 * C₃))) (max C₄ (max C₅ C₆))
  let P_all : ℝ := 2 / c₁ + P₂ + P₃ + P₄ + P₅ + P₆
  refine ⟨C_all, by positivity, P_all, by positivity, fun {n m} hn hm hCm {x_s} hxs ↦ ?_⟩
  let μ := properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let P := Measure.pi (fun _ : Fin m ↦ μ)
  have hlogn := half_lt_log_of_two_le hn
  have hlogn3 : (1 / 8 : ℝ) < (Real.log n) ^ 3 := by nlinarith only [hlogn, sq_nonneg (Real.log n)]
  have hmono_C {D : ℝ} (hD : D ≤ C_all) : D * (n : ℝ) * (Real.log n) ^ 3 ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _))
      (by linarith only [hlogn3])).trans hCm
  have hC₁m : C₁ * (n : ℝ) ≤ (m : ℝ) := by
    have h1 := hmono_C ((le_max_left _ _).trans (le_max_left _ _))
    nlinarith only [h1, hlogn3, hC₁, Nat.cast_nonneg (α := ℝ) n]
  have hC₂m := scale_nlog3_to_nlog hC₂.le hn
    (hmono_C (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
  have hC₃m := scale_nlog3_to_nlog hC₃.le hn
    (hmono_C (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
  have hC₄m := hmono_C ((le_max_left _ _).trans (le_max_right _ _))
  have hC₅m := hmono_C (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hC₆m := hmono_C (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  set E_cov : Set (Fin m → Fin n → ℂ) := {w | ∀ y : EuclideanSpace ℂ (Fin n),
    |(1 / (m : ℝ)) * ∑ k : Fin m, ‖⟪WithLp.toLp 2 (w k), y⟫_ℂ‖ ^ 2 - ‖y‖ ^ 2| ≤
      (1 / 2 : ℝ) * ‖y‖ ^ 2}
  have hB₁ : P.real E_covᶜ ≤ (2 / c₁) / (m : ℝ) := by
    have hcl : IsClosed E_cov := by
      simpa only [E_cov, Set.ofPred_forall] using isClosed_iInter fun y ↦
        isClosed_le (by fun_prop) continuous_const
    have hsub : 1 - 2 * Real.exp (-c₁ * (m : ℝ)) ≤ P.real E_cov :=
      (hcov (by omega) hm hC₁m).trans (measureReal_mono (fun w hw ↦ hw.1) (measure_ne_top P _))
    exact ((measureReal_compl_le_of_isClosed P hcl hsub).trans
      (mul_le_mul_of_nonneg_left (exp_neg_mul_le_div hc₁ hm) zero_le_two)).trans_eq (by ring)
  obtain ⟨B₂, hB₂, hgood₂⟩ := hhess hn hm hC₂m hxs
  obtain ⟨B₃, hB₃, hgood₃⟩ := hrad hn hm hC₃m hxs
  let E_dir (lam μ_c δ : ℝ) : Set (Fin m → Fin n → ℂ) := {w |
    let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
    let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
    ∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ ≤ 21 / 20 →
      lam * (2 * ‖x‖ ^ 4 - ‖x‖ ^ 2 - ‖⟪x_s, x⟫_ℂ‖ ^ 2) +
          2 * μ_c * (⟪x_s, x⟫_ℂ).re * (‖x‖ ^ 2 - 1) - δ ≤
        (⟪lam • x + μ_c • x_s, phaseQuarticGrad v b x⟫_ℂ).re}
  have hdir_cl (lam μ_c δ : ℝ) : IsClosed (E_dir lam μ_c δ) := by
    simpa only [E_dir, Set.ofPred_forall] using isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (by simp_rw [re_inner_linearComb_phaseQuarticGrad_eq]; fun_prop)
  set B₄ := (E_dir 1 0 (1 / 1000))ᶜ; set B₅ := (E_dir 1 1 (1 / 1000))ᶜ
  set B₆ := (E_dir (1 / 5000) (-1) (1 / 20000))ᶜ
  have hB₄ : P.real B₄ ≤ P₄ / (m : ℝ) :=
    measureReal_compl_le_of_isClosed P (hdir_cl _ _ _) (hdir4 hn hm hC₄m hxs)
  have hB₅ : P.real B₅ ≤ P₅ / (m : ℝ) :=
    measureReal_compl_le_of_isClosed P (hdir_cl _ _ _) (hdir5 hn hm hC₅m hxs)
  have hB₆ : P.real B₆ ≤ P₆ / (m : ℝ) :=
    measureReal_compl_le_of_isClosed P (hdir_cl _ _ _) (hdir6 hn hm hC₆m hxs)
  let B_all := E_covᶜ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ (B₅ ∪ B₆))))
  have hB_all : P.real B_all ≤ P_all / (m : ℝ) := by
    have h1 := measureReal_union_le (μ := P) E_covᶜ (B₂ ∪ (B₃ ∪ (B₄ ∪ (B₅ ∪ B₆))))
    have h2 := measureReal_union_le (μ := P) B₂ (B₃ ∪ (B₄ ∪ (B₅ ∪ B₆)))
    have h3 := measureReal_union_le (μ := P) B₃ (B₄ ∪ (B₅ ∪ B₆))
    have h4 := measureReal_union_le (μ := P) B₄ (B₅ ∪ B₆)
    have h5 := measureReal_union_le (μ := P) B₅ B₆
    linarith only [h1, h2, h3, h4, h5, hB₁, hB₂, hB₃, hB₄, hB₅, hB₆,
      show (2 / c₁) / (m : ℝ) + P₂ / (m : ℝ) + P₃ / (m : ℝ) + P₄ / (m : ℝ) + P₅ / (m : ℝ) +
        P₆ / (m : ℝ) = P_all / (m : ℝ) by dsimp only [P_all]; ring]
  refine measureReal_univ_sub_le_of_union P (fun w ↦ ?_) hB_all
  by_cases hw : w ∈ B_all
  · exact Or.inr hw
  · left; dsimp only
    let v : Fin m → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (w k)
    let b : Fin m → ℝ := fun k ↦ ‖⟪v k, x_s⟫_ℂ‖
    have hw_cov : w ∈ E_cov := by by_contra h; exact hw (Or.inl h)
    have hw2 := hgood₂ w (fun h ↦ hw (Or.inr (Or.inl h)))
    have hw3 := hgood₃ w (fun h ↦ hw (Or.inr (Or.inr (Or.inl h))))
    have hw4 : w ∈ E_dir 1 0 (1 / 1000) := by
      by_contra h; exact hw (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hw5 : w ∈ E_dir 1 1 (1 / 1000) := by
      by_contra h; exact hw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hw6 : w ∈ E_dir (1 / 5000) (-1) (1 / 20000) := by
      by_contra h; exact hw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    refine ⟨?_, fun x hgrad hhess ↦ ?_⟩
    · rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro y hy
      have hzero : ∑ k : Fin m, ‖⟪v k, y⟫_ℂ‖ ^ 2 = 0 := Finset.sum_eq_zero fun k _ ↦ by
        simp [(Submodule.mem_orthogonal _ y).mp hy (v k) (Submodule.subset_span ⟨k, rfl⟩)]
      have hbd := hw_cov y
      rw [hzero, mul_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)] at hbd
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖y‖]))
    · let e : ℂ := Complex.exp ((-(⟪x_s, x⟫_ℂ).arg : ℝ) * Complex.I)
      let x' : EuclideanSpace ℂ (Fin n) := e • x
      obtain ⟨hre, hn_in, hr0, hxn, hpd, hgx', hsd⟩ :=
        phase_rotate_critical_point v x_s x hgrad hhess
      rw [← hpd]; by_contra hgt; push Not at hgt
      have hnorm_le : ‖x'‖ ≤ 21 / 20 := by
        by_contra hbig; push Not at hbig
        have hpos := hw3 x' hbig
        rw [hgx', inner_zero_right, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
      set r : ℝ := (⟪x_s, x'⟫_ℂ).re; set ρ : ℝ := ‖x'‖ ^ 2
      have hr2 : r ^ 2 ≤ ρ := pow_le_pow_left₀ hr0 (by
        rw [← hn_in]; exact (norm_inner_le_norm (𝕜 := ℂ) x_s x').trans_eq (by rw [hxs, one_mul])) 2
      have hnotZ1 : 1 / 20 < r ∨ (19 / 20 : ℝ) ^ 2 < ρ := by
        by_contra h; push Not at h
        exact not_lt.mpr hsd (hw2 x' (by rw [hn_in]; exact h.1)
          (by nlinarith only [h.2, norm_nonneg x']))
      have hdist : 1 / 64 < ρ + 1 - 2 * r := by
        have hsq := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : 2 ≠ 0)
        rw [phaseDist_sq, hxs, norm_inner_symm x' x_s, hn_in] at hsq; linarith only [hsq]
      have hdir_eval {lam μ_c δ : ℝ} (h : w ∈ E_dir lam μ_c δ) :
          lam * (2 * ρ ^ 2 - ρ - r ^ 2) + 2 * μ_c * r * (ρ - 1) - δ ≤ 0 := by
        have hx := h x' hnorm_le
        rw [hgx', inner_zero_right, Complex.zero_re, hn_in] at hx
        linarith only [hx, show ‖x'‖ ^ 4 = ρ ^ 2 by dsimp only [ρ]; ring]
      exact landscape_algebraic_contradiction hr0 hr2 hnotZ1 hdist
        (by linarith only [hdir_eval hw4]) (by linarith only [hdir_eval hw5])
        (by linarith only [hdir_eval hw6])

end PaperLib.Optimization

end
