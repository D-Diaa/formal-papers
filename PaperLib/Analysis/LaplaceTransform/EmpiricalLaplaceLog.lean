module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Empirical Exponential Sample Sums, Log-Norm Vertical Bounds, and Tail Estimates

This module develops analytic and complex-function-theoretic estimates for empirical
Laplace--Stieltjes sums `expSampleSum x m z = m⁻¹ * ∑_{j < m} exp (-z * x j)` of nonnegative
real samples `x : ℕ → ℝ`. Using Jensen's formula, Blaschke canonical factorization, and the
Poisson integral formula for harmonic logarithms on discs, it proves a quantitative vertical
$L^1$ bound on `‖Complex.log (expSampleSum x m (c + i y))‖` along `Re(z) = c > 0` in terms of a
positive lower bound on the zero-atom proportion `pZero x m`. It also proves vertical-line
Lipschitz continuity of `expSampleSum`, the vertical inverse-square-root integral bound, and
exponential tail integral estimates for probability measures supported on `(0, ∞)`.

## Main declarations

- `LaplaceTransform.expSampleSum`, `LaplaceTransform.expSampleSum_def`,
  `LaplaceTransform.expSampleSum_zero`, `LaplaceTransform.norm_expSampleSum_le_one`,
  `LaplaceTransform.norm_expSampleSum_sub_expSampleSum_le`: empirical exponential sample sum,
  right-half-plane unit bound, and vertical-line Lipschitz bound.
- `LaplaceTransform.pZero`, `LaplaceTransform.pZero_def`, `LaplaceTransform.pZero_zero`,
  `LaplaceTransform.pZero_nonneg`, `LaplaceTransform.pZero_le_one`,
  `LaplaceTransform.re_expSampleSum_ofReal_ge`: zero-atom proportion and real-axis lower bound.
- `LaplaceTransform.intervalIntegrable_norm_complexLog_expSampleSum`,
  `LaplaceTransform.integral_norm_complexLog_expSampleSum_le`: vertical $L^1$ bound on
  $\|\mathrm{Log}(\mathrm{expSampleSum})\|$ via Jensen's inequality and the Poisson kernel.
- `LaplaceTransform.integral_inv_sqrt_add_sq_le`,
  `LaplaceTransform.tendsto_integral_exp_neg_mul_atTop`,
  `LaplaceTransform.integral_Ioi_exp_neg_mul_eq`,
  `LaplaceTransform.integral_Ioi_exp_neg_sub_le_inv_mul`: vertical inverse-square-root bound and
  exponential tail estimates.
-/

public section

namespace LaplaceTransform

open MeasureTheory Set Filter Metric
open scoped Topology Interval ComplexConjugate

/-!
## Empirical Exponential Sample Sums and Zero-Atom Bounds
-/

/-- Empirical exponential sum `m⁻¹ * ∑_{j < m} exp (-z * x j)` associated with a sample
sequence `x : ℕ → ℝ` of size `m`. -/
noncomputable def expSampleSum (x : ℕ → ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  (1 / (m : ℂ)) * ∑ j ∈ Finset.range m, Complex.exp (-z * (x j : ℂ))

/-- Unfolding lemma for `LaplaceTransform.expSampleSum`. -/
lemma expSampleSum_def (x : ℕ → ℝ) (m : ℕ) (z : ℂ) :
    expSampleSum x m z =
      (1 / (m : ℂ)) * ∑ j ∈ Finset.range m, Complex.exp (-z * (x j : ℂ)) := by
  unfold expSampleSum; rfl

/-- The empirical exponential sum of sample size `0` vanishes identically. -/
@[simp, grind =] lemma expSampleSum_zero (x : ℕ → ℝ) (z : ℂ) : expSampleSum x 0 z = 0 := by
  simp [expSampleSum_def]

private lemma norm_expSampleSum_le_one_aux {x : ℕ → ℝ} {m : ℕ} (hm : 0 < m)
    (hx : ∀ j < m, 0 ≤ x j) {z : ℂ} (hz : 0 ≤ z.re) : ‖expSampleSum x m z‖ ≤ 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [expSampleSum_def, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hsum : ‖∑ j ∈ Finset.range m, Complex.exp (-z * (x j : ℂ))‖ ≤ (m : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun j hj ↦ (?_ : ‖Complex.exp (-z * (x j : ℂ))‖ ≤ 1))).trans
      (by simp)
    rw [Complex.norm_exp, (show (-z * (x j : ℂ)).re = -z.re * x j by simp [Complex.mul_re])]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz)
      (hx j (Finset.mem_range.mp hj)))
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (one_div_mul_cancel hm_pos.ne')

/-- For nonnegative samples `x j` (`j < m`), `expSampleSum x m z` has norm at most `1` on the
closed right half-plane `0 ≤ z.re`. -/
theorem norm_expSampleSum_le_one {x : ℕ → ℝ} {m : ℕ}
    (hx : ∀ j < m, 0 ≤ x j) {z : ℂ} (hz : 0 ≤ z.re) : ‖expSampleSum x m z‖ ≤ 1 := by
  by_cases hm : m = 0
  · subst hm; simp
  · exact norm_expSampleSum_le_one_aux (Nat.pos_of_ne_zero hm) hx hz

/-- Vertical-line Lipschitz continuity of `expSampleSum x m` along `Re(z) = c > 0` for
nonnegative samples `x j` (`j < m`). -/
theorem norm_expSampleSum_sub_expSampleSum_le {x : ℕ → ℝ} {m : ℕ}
    (hx : ∀ j < m, 0 ≤ x j) {c : ℝ} (hc : 0 < c) (y₁ y₂ : ℝ) :
    ‖expSampleSum x m ((c : ℂ) + (y₁ : ℂ) * Complex.I) -
      expSampleSum x m ((c : ℂ) + (y₂ : ℂ) * Complex.I)‖ ≤ |y₁ - y₂| / c := by
  by_cases hm : m = 0
  · subst hm; simp only [expSampleSum_zero, sub_self, norm_zero]; positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  let z₁ : ℂ := (c : ℂ) + (y₁ : ℂ) * Complex.I
  let z₂ : ℂ := (c : ℂ) + (y₂ : ℂ) * Complex.I
  rw [expSampleSum_def, expSampleSum_def, ← mul_sub, norm_mul, norm_div, norm_one,
    Complex.norm_natCast, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range m,
      ‖Complex.exp (-z₁ * (x j : ℂ)) - Complex.exp (-z₂ * (x j : ℂ))‖ ≤ |y₁ - y₂| / c := by
    intro j hj
    have hxj : 0 ≤ x j := hx j (Finset.mem_range.mp hj)
    have hfac : Complex.exp (-z₁ * (x j : ℂ)) - Complex.exp (-z₂ * (x j : ℂ)) =
        Complex.exp (-z₂ * (x j : ℂ)) *
          (Complex.exp (Complex.I * (((y₂ - y₁) * x j : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; dsimp [z₁, z₂]; push_cast; ring
    have hnorm_e : ‖Complex.exp (-z₂ * (x j : ℂ))‖ = Real.exp (-c * x j) := by
      rw [Complex.norm_exp]; simp [z₂, Complex.mul_re]
    have hnorm_osc :
        ‖Complex.exp (Complex.I * (((y₂ - y₁) * x j : ℝ) : ℂ)) - 1‖ ≤ |y₁ - y₂| * x j := by
      rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
        show |(2 : ℝ)| = 2 by norm_num]
      have hsin := Real.abs_sin_le_abs (x := ((y₂ - y₁) * x j) / 2)
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, abs_mul, abs_sub_comm y₂ y₁,
        abs_of_nonneg hxj] at hsin
      linarith
    have hte : x j * Real.exp (-c * x j) ≤ 1 / c := by
      have hexp : c * x j ≤ Real.exp (c * x j) := by linarith [Real.add_one_le_exp (c * x j)]
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hc]
      nlinarith
    rw [hfac, norm_mul, hnorm_e]
    calc Real.exp (-c * x j) * ‖Complex.exp (Complex.I * (((y₂ - y₁) * x j : ℝ) : ℂ)) - 1‖
        ≤ Real.exp (-c * x j) * (|y₁ - y₂| * x j) :=
          mul_le_mul_of_nonneg_left hnorm_osc (Real.exp_pos _).le
      _ = |y₁ - y₂| * (x j * Real.exp (-c * x j)) := by ring
      _ ≤ |y₁ - y₂| * (1 / c) := mul_le_mul_of_nonneg_left hte (abs_nonneg _)
      _ = |y₁ - y₂| / c := by ring
  have hsum :
      ‖∑ j ∈ Finset.range m,
          (Complex.exp (-z₁ * (x j : ℂ)) - Complex.exp (-z₂ * (x j : ℂ)))‖ ≤
        (m : ℝ) * (|y₁ - y₂| / c) :=
    (norm_sum_le _ _).trans
      ((Finset.sum_le_sum hterm).trans (by simp [Finset.card_range]))
  calc (1 / (m : ℝ)) *
        ‖∑ j ∈ Finset.range m,
          (Complex.exp (-z₁ * (x j : ℂ)) - Complex.exp (-z₂ * (x j : ℂ)))‖
      ≤ (1 / (m : ℝ)) * ((m : ℝ) * (|y₁ - y₂| / c)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = |y₁ - y₂| / c := by field_simp [hm_pos.ne']

/-- Proportion of indices `j < m` with `x j = 0`. -/
noncomputable def pZero (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  (((Finset.range m).filter (fun j ↦ x j = 0)).card : ℝ) / (m : ℝ)

/-- Unfolding lemma for `LaplaceTransform.pZero`. -/
lemma pZero_def (x : ℕ → ℝ) (m : ℕ) :
    pZero x m = (((Finset.range m).filter (fun j ↦ x j = 0)).card : ℝ) / (m : ℝ) := by
  unfold pZero; rfl

/-- The zero-sample proportion vanishes for sample size `0`. -/
@[simp, grind =] lemma pZero_zero (x : ℕ → ℝ) : pZero x 0 = 0 := by simp [pZero_def]

/-- The zero-sample proportion is nonnegative. -/
lemma pZero_nonneg (x : ℕ → ℝ) (m : ℕ) : 0 ≤ pZero x m := by rw [pZero_def]; positivity

/-- The zero-sample proportion is at most `1`. -/
lemma pZero_le_one (x : ℕ → ℝ) (m : ℕ) : pZero x m ≤ 1 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [pZero_def]
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.card_filter_le (Finset.range m) _).trans_eq (Finset.card_range m)

/-- On the real axis, `(expSampleSum x m (a : ℂ)).re` is bounded below by `pZero x m`. -/
theorem re_expSampleSum_ofReal_ge (x : ℕ → ℝ) (m : ℕ) (a : ℝ) :
    pZero x m ≤ (expSampleSum x m (a : ℂ)).re := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hre : (expSampleSum x m (a : ℂ)).re =
        (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, Real.exp (-a * x j) := by
      rw [expSampleSum_def, (show (1 / (m : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) by push_cast; rfl),
        (show ∑ j ∈ Finset.range m, Complex.exp (-(a : ℂ) * (x j : ℂ)) =
          ((∑ j ∈ Finset.range m, Real.exp (-a * x j) : ℝ) : ℂ) by
            rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
              rw [Complex.ofReal_exp]; congr 1; push_cast; ring),
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre, pZero_def, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    calc
      (((Finset.range m).filter (fun j ↦ x j = 0)).card : ℝ)
          = ∑ j ∈ (Finset.range m).filter (fun j ↦ x j = 0), Real.exp (-a * x j) := by
            simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
            exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
      _ ≤ ∑ j ∈ Finset.range m, Real.exp (-a * x j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ (Real.exp_pos _).le

/-!
## Log-Norm Vertical Integral Bounds via Jensen and Poisson Formulas
-/

private lemma analyticOnNhd_expSampleSum (x : ℕ → ℝ) (m : ℕ) :
    AnalyticOnNhd ℂ (expSampleSum x m) univ := by
  intro z _
  have hsum : AnalyticAt ℂ
      (fun w : ℂ ↦ ∑ j ∈ Finset.range m, Complex.exp (-w * (x j : ℂ))) z := by
    induction m with
    | zero => simpa using analyticAt_const
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (analyticAt_id.neg.mul analyticAt_const).cexp
  exact ((analyticAt_const (v := (1 / (m : ℂ)))).mul hsum).congr
    (Eventually.of_forall fun w ↦ by simp only [Pi.mul_apply, expSampleSum_def])

private lemma norm_complexLog_le (w : ℂ) : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
  rw [Complex.log]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr; exact Complex.abs_arg_le_pi _

/-- On any vertical line `c + i y`, `‖Complex.log (expSampleSum x m (c + i y))‖` is interval
integrable on `(-U)..U`. -/
theorem intervalIntegrable_norm_complexLog_expSampleSum (x : ℕ → ℝ) (m : ℕ) (c U : ℝ) :
    IntervalIntegrable
      (fun y : ℝ ↦ ‖Complex.log (expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I))‖)
      volume (-U) U := by
  let φ : ℝ → ℂ := fun y ↦ expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I)
  have hφ_cont : Continuous φ :=
    (analyticOnNhd_expSampleSum x m).continuousOn.comp_continuous (by fun_prop) (fun _ ↦ mem_univ _)
  have hφ_an : AnalyticOnNhd ℝ φ univ := fun y _ ↦
    ((analyticOnNhd_expSampleSum x m _ (mem_univ _)).restrictScalars).comp
      (analyticAt_const.add ((Complex.ofRealCLM.analyticAt y).mul analyticAt_const))
  have h_bd : IntervalIntegrable (fun y : ℝ ↦ |Real.log ‖φ y‖| + Real.pi) volume (-U) U :=
    (hφ_an.mono (subset_univ _)).meromorphicOn.intervalIntegrable_log_norm.abs.add
      intervalIntegrable_const
  rw [intervalIntegrable_iff] at h_bd ⊢
  refine h_bd.mono' (Complex.measurable_log.comp hφ_cont.measurable).norm.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_complexLog_le (φ y)

private lemma intervalIntegral_finset_sum_mul {ι : Type*} (t : Finset ι)
    (f : ι → ℝ) (g : ι → ℝ → ℝ) (a b : ℝ)
    (hg : ∀ i ∈ t, IntervalIntegrable (g i) volume a b) :
    ∫ y in a..b, (∑ i ∈ t, f i * g i y) = ∑ i ∈ t, f i * ∫ y in a..b, g i y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    have ht_int : IntervalIntegrable (fun y ↦ ∑ j ∈ t, f j * g j y) volume a b := by
      convert IntervalIntegrable.sum t fun j hj ↦ (hg j (Finset.mem_insert_of_mem hj)).const_mul
        (f j) using 1
      ext y; simp
    rw [intervalIntegral.integral_add ((hg i (Finset.mem_insert_self i t)).const_mul _) ht_int,
      intervalIntegral.integral_const_mul, ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma integral_log_two_mul_div_abs_sub_le {R₀ U y₀ : ℝ}
    (hR₀ : 0 < R₀) (hU : 0 < U) (hUR : U ≤ R₀) (hy₀ : |y₀| ≤ R₀) :
    IntervalIntegrable (fun y : ℝ ↦ Real.log (2 * R₀ / |y - y₀|)) volume (-U) U ∧
      ∫ y in (-U)..U, Real.log (2 * R₀ / |y - y₀|) ≤ 4 * R₀ := by
  have h_log_abs_int : ∀ a b : ℝ,
      IntervalIntegrable (fun y : ℝ ↦ Real.log |y - y₀|) volume a b := fun a b ↦ by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ Real.log |t|) volume (a - y₀) (b - y₀) :=
      intervalIntegral.intervalIntegrable_log'.congr fun t _ ↦ (Real.log_abs t).symm
    simpa using h1.comp_sub_right y₀
  have h_int_any : ∀ a b : ℝ,
      IntervalIntegrable (fun y : ℝ ↦ Real.log (2 * R₀ / |y - y₀|)) volume a b := fun a b ↦ by
    refine ((intervalIntegrable_const (c := Real.log (2 * R₀))).sub
      (h_log_abs_int a b)).congr_ae ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton y₀))] with y hy
    rw [Real.log_div (by positivity) (abs_ne_zero.mpr (sub_ne_zero.mpr (by simpa using hy)))]
  refine ⟨h_int_any (-U) U, ?_⟩
  have h_mono : ∫ y in (-U)..U, Real.log (2 * R₀ / |y - y₀|) ≤
      ∫ y in (-R₀)..R₀, Real.log (2 * R₀ / |y - y₀|) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_mono_set (h_int_any (-R₀) R₀).1 ?_
      (Eventually.of_forall fun _ hy ↦ Set.Ioc_subset_Ioc (by linarith) hUR hy)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    by_cases hy0 : y = y₀
    · subst hy0; simp
    · have hy_abs : |y| ≤ R₀ := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
      exact Real.log_nonneg ((one_le_div (abs_pos.mpr (sub_ne_zero.mpr hy0))).mpr
        ((abs_sub y y₀).trans (by linarith)))
  have h_eval : ∫ y in (-R₀)..R₀, Real.log (2 * R₀ / |y - y₀|) =
      (2 * R₀) * Real.log (2 * R₀) - ∫ y in (-R₀)..R₀, Real.log |y - y₀| := by
    have h_ae_iv : ∀ᵐ y ∂volume, y ∈ Ι (-R₀) R₀ →
        Real.log (2 * R₀ / |y - y₀|) = Real.log (2 * R₀) - Real.log |y - y₀| := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton y₀)] with y hy _
      rw [Real.log_div (by positivity) (abs_ne_zero.mpr (sub_ne_zero.mpr (by simpa using hy)))]
    rw [intervalIntegral.integral_congr_ae h_ae_iv,
      intervalIntegral.integral_sub intervalIntegrable_const (h_log_abs_int (-R₀) R₀),
      intervalIntegral.integral_const]; ring
  let a₁ : ℝ := R₀ + y₀; let b₁ : ℝ := R₀ - y₀
  have ha₁_nn : 0 ≤ a₁ := by linarith [(abs_le.mp hy₀).1]
  have hb₁_nn : 0 ≤ b₁ := by linarith [(abs_le.mp hy₀).2]
  have h_log_abs_eval : ∫ y in (-R₀)..R₀, Real.log |y - y₀| =
      (a₁ * Real.log a₁ - a₁) + (b₁ * Real.log b₁ - b₁) := by
    have h_shift := intervalIntegral.integral_comp_sub_right (fun t ↦ Real.log |t|) y₀
      (a := -R₀) (b := R₀)
    have h_neg : ∫ t in (-a₁)..0, Real.log |t| = ∫ t in (0 : ℝ)..a₁, Real.log t := by
      have hc0 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a₁) (fun t ↦ Real.log |t|)
      simp only [abs_neg, neg_zero] at hc0
      rw [← hc0]; exact intervalIntegral.integral_congr fun t _ ↦ Real.log_abs t
    have h_pos : ∫ t in (0 : ℝ)..b₁, Real.log |t| = ∫ t in (0 : ℝ)..b₁, Real.log t :=
      intervalIntegral.integral_congr fun t _ ↦ Real.log_abs t
    rw [show -R₀ - y₀ = -a₁ by ring, show R₀ - y₀ = b₁ by rfl] at h_shift
    rw [h_shift, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegral.intervalIntegrable_log'.congr fun t _ ↦ (Real.log_abs t).symm)
      (intervalIntegral.intervalIntegrable_log'.congr fun t _ ↦ (Real.log_abs t).symm),
      h_neg, h_pos, integral_log_from_zero, integral_log_from_zero]
  have h_half_bd : ∀ s : ℝ, 0 ≤ s → s + s * (Real.log (2 * R₀) - Real.log s) ≤ 2 * R₀ := by
    intro s hs0
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp; linarith
    · have hlog : Real.log (2 * R₀) - Real.log s ≤ 2 * R₀ / s - 1 := by
        rw [← Real.log_div (by positivity) hs_pos.ne']
        exact Real.log_le_sub_one_of_pos (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hlog hs_pos.le
      rw [show s * (2 * R₀ / s - 1) = 2 * R₀ - s by field_simp [hs_pos.ne'] ] at hmul
      linarith
  have h_sum_eq : (2 * R₀) * Real.log (2 * R₀) -
      ((a₁ * Real.log a₁ - a₁) + (b₁ * Real.log b₁ - b₁)) =
      (a₁ + a₁ * (Real.log (2 * R₀) - Real.log a₁)) +
        (b₁ + b₁ * (Real.log (2 * R₀) - Real.log b₁)) := by
    rw [← (show a₁ + b₁ = 2 * R₀ by dsimp [a₁, b₁]; ring)]; ring
  linarith [h_mono, h_eval, h_log_abs_eval, h_sum_eq, h_half_bd a₁ ha₁_nn, h_half_bd b₁ hb₁_nn]

private lemma one_le_norm_canonicalFactor {R₀ : ℝ} {i w : ℂ}
    (hi : i ∈ ball 0 R₀) (hw : w ∈ closedBall 0 R₀) (hwi : w ≠ i) :
    1 ≤ ‖Complex.canonicalFactor R₀ i w‖ := by
  have hR₀ : 0 < R₀ := pos_of_mem_ball hi
  rw [mem_ball_zero_iff] at hi; rw [mem_closedBall_zero_iff] at hw
  have hden_ne : (R₀ : ℂ) * (w - i) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hR₀.ne') (sub_ne_zero.mpr hwi)
  rw [Complex.canonicalFactor_apply, norm_div, one_le_div (norm_pos_iff.mpr hden_ne)]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_sub, Complex.normSq_sub,
    ← Complex.ofReal_pow, Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_conj,
    (show ((R₀ ^ 2 : ℝ) * starRingEnd ℂ (starRingEnd ℂ i * w)).re =
      R₀ ^ 2 * (w * starRingEnd ℂ i).re by
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.re_ofReal_mul,
          mul_comm w (starRingEnd ℂ i)]; simp [mul_comm])]
  have hi_sq : Complex.normSq i < R₀ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]; exact sq_lt_sq' (by linarith [norm_nonneg i]) hi
  have hw_sq : Complex.normSq w ≤ R₀ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]; exact sq_le_sq' (by linarith [norm_nonneg w]) hw
  nlinarith

private lemma jensen_divisor_bound_expSampleSum {f₀ : ℂ → ℂ} {c U p₀ R₀ R'' : ℝ}
    (hc : 0 < c) (hp0 : 0 < p₀) (hR₀_pos : 0 < R₀) (hR₀_lt_R'' : R₀ < R'')
    (hdiff : c / 16 ≤ R'' - R₀) (hR''_eq : R'' = 7 * c / 8 + 2 * U ^ 2 / c)
    (hf₀_an : AnalyticOnNhd ℂ f₀ univ) (hf₀_zero_norm : p₀ ≤ ‖f₀ 0‖)
    (hf₀_zero_ne : f₀ 0 ≠ 0) (hf₀_norm_le : ∀ ζ ∈ closedBall (0 : ℂ) R'', ‖f₀ ζ‖ ≤ 1) :
    (∑ᶠ u, (MeromorphicOn.divisor f₀ (closedBall 0 R₀) u : ℝ)) ≤
      (14 + 32 * U ^ 2 / c ^ 2) * Real.log (1 / p₀) := by
  have hR''_pos : 0 < R'' := hR₀_pos.trans hR₀_lt_R''
  have hp0_le_one : p₀ ≤ 1 := hf₀_zero_norm.trans (hf₀_norm_le 0 (mem_closedBall_self hR''_pos.le))
  have hlog_p0_nn : 0 ≤ Real.log (1 / p₀) := Real.log_nonneg ((one_le_div hp0).mpr hp0_le_one)
  have hsum := AnalyticOnNhd.sum_divisor_le (c := (0 : ℂ)) (r := R₀) (R := R'') (M := 1)
    (by rwa [abs_of_pos hR₀_pos]) (by rwa [abs_of_pos hR₀_pos, abs_of_pos hR''_pos])
    le_rfl (hf₀_an.mono (subset_univ _)) hf₀_zero_ne
    (fun ζ hζ ↦ hf₀_norm_le ζ (sphere_subset_closedBall (by rwa [abs_of_pos hR''_pos] at hζ)))
  rw [abs_of_pos hR₀_pos] at hsum
  have h_log_num : Real.log (1 / ‖f₀ 0‖) ≤ Real.log (1 / p₀) :=
    Real.log_le_log (one_div_pos.mpr (by linarith)) (one_div_le_one_div_of_le hp0 hf₀_zero_norm)
  have h_log_den : c / (16 * R'') ≤ Real.log (R'' / R₀) := by
    have h_inv : -Real.log (R'' / R₀) ≤ R₀ / R'' - 1 := by
      rw [← Real.log_inv, inv_div]; exact Real.log_le_sub_one_of_pos (div_pos hR₀_pos hR''_pos)
    have h2 : c / (16 * R'') ≤ 1 - R₀ / R'' := by
      rw [show (1 : ℝ) - R₀ / R'' = (R'' - R₀) / R'' by field_simp [hR''_pos.ne'],
        show c / (16 * R'') = (c / 16) / R'' by ring]
      exact div_le_div_of_nonneg_right hdiff hR''_pos.le
    linarith
  have h_log_den_pos : 0 < Real.log (R'' / R₀) :=
    Real.log_pos ((one_lt_div hR₀_pos).mpr hR₀_lt_R'')
  have h_inv_log : (Real.log (R'' / R₀))⁻¹ ≤ 14 + 32 * U ^ 2 / c ^ 2 := by
    have h1 : (Real.log (R'' / R₀))⁻¹ ≤ 16 * R'' / c := by
      rw [inv_le_iff_one_le_mul₀ h_log_den_pos]
      exact (show (1 : ℝ) = (16 * R'' / c) * (c / (16 * R'')) by
        field_simp [hc.ne', hR''_pos.ne']).le.trans
        (mul_le_mul_of_nonneg_left h_log_den (by positivity))
    rwa [show 16 * R'' / c = 14 + 32 * U ^ 2 / c ^ 2 by
      rw [hR''_eq]; field_simp [hc.ne']; ring] at h1
  have h_cast : (∑ᶠ u, (MeromorphicOn.divisor f₀ (closedBall 0 R₀) u : ℝ)) =
      ((∑ᶠ u, MeromorphicOn.divisor f₀ (closedBall 0 R₀) u : ℤ) : ℝ) :=
    (map_finsum (Int.castRingHom ℝ)
      ((MeromorphicOn.divisor f₀ (closedBall 0 R₀)).finiteSupport
        (isCompact_closedBall 0 R₀))).symm
  exact ((h_cast ▸ hsum).trans (div_le_div_of_nonneg_right h_log_num h_log_den_pos.le)).trans
    (by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left h_inv_log hlog_p0_nn).trans_eq (by ring))

private lemma poisson_nonvanishing_bound {h : ℂ → ℂ} {c U p₀ r R' R₀ : ℝ}
    (hc : 0 < c) (hR₀_pos : 0 < R₀) (hr_lt_R' : r < R') (hR'_lt_R₀ : R' < R₀)
    (hr_eq : r = c / 4 + 2 * U ^ 2 / c) (hR'_eq : R' = 3 * c / 4 + 2 * U ^ 2 / c)
    (h_an : AnalyticOnNhd ℂ h (closedBall 0 R₀)) (h_ne : ∀ z ∈ closedBall (0 : ℂ) R₀, h z ≠ 0)
    (h_sphere : ∀ z ∈ sphere (0 : ℂ) R₀, Real.log ‖h z‖ ≤ 0)
    (h_origin : Real.log p₀ ≤ Real.log ‖h 0‖) :
    ∀ w ∈ closedBall (0 : ℂ) r,
      0 ≤ -Real.log ‖h w‖ ∧ -Real.log ‖h w‖ ≤ (2 + 8 * U ^ 2 / c ^ 2) * Real.log (1 / p₀) := by
  intro w hw
  have hr_lt_R₀ : r < R₀ := hr_lt_R'.trans hR'_lt_R₀
  have hr_nonneg : 0 ≤ r := by rw [hr_eq]; positivity
  have hw_ball : w ∈ ball (0 : ℂ) R₀ := closedBall_subset_ball hr_lt_R₀ hw
  have h_harm : InnerProductSpace.HarmonicOnNhd (fun z : ℂ ↦ Real.log ‖h z‖)
      (closedBall 0 R₀) := fun z hz ↦ (h_an z hz).harmonicAt_log_norm (h_ne z hz)
  have h_neg_pif : -Real.log ‖h w‖ =
      Real.circleAverage (fun z ↦ poissonKernel 0 w z * (-Real.log ‖h z‖)) 0 R₀ := by
    have h_eq : (fun z ↦ poissonKernel 0 w z * (-Real.log ‖h z‖)) =
        fun z ↦ (-1 : ℝ) • (poissonKernel 0 w • fun z ↦ Real.log ‖h z‖) z := by ext z; simp
    rw [h_eq, Real.circleAverage_fun_smul, h_harm.circleAverage_poissonKernel_smul hw_ball]; simp
  have h_ci_log : CircleIntegrable (fun z ↦ -Real.log ‖h z‖) 0 R₀ :=
    ((h_an.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm_of_nonneg
      hR₀_pos.le).neg
  have h_ci_prod : CircleIntegrable (fun z ↦ poissonKernel 0 w z * (-Real.log ‖h z‖)) 0 R₀ := by
    refine h_ci_log.fun_continuousOn_mul ?_
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    refine Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere ?_)
    intro hmem; rw [mem_sphere_zero_iff_norm, abs_of_pos hR₀_pos] at hmem
    rw [mem_ball_zero_iff] at hw_ball; linarith
  have h_nonneg : 0 ≤ -Real.log ‖h w‖ := by
    rw [h_neg_pif]
    refine Real.circleAverage_nonneg_of_nonneg fun z hz ↦ ?_
    rw [abs_of_pos hR₀_pos] at hz
    have hpk_nn : 0 ≤ poissonKernel 0 w z := by
      rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
      have hre := le_re_herglotzRieszKernel (c := 0) (z := z) (w := w) (R := R₀) hz hw_ball
      simp only [sub_zero] at hre ⊢
      exact (div_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hw_ball).le)
        (add_pos_of_pos_of_nonneg hR₀_pos (norm_nonneg w)).le).trans hre
    exact mul_nonneg hpk_nn (neg_nonneg.mpr (h_sphere z hz))
  refine ⟨h_nonneg, ?_⟩
  have h_pk_ub : ∀ z ∈ sphere (0 : ℂ) |R₀|,
      poissonKernel 0 w z * (-Real.log ‖h z‖) ≤
        (2 + 8 * U ^ 2 / c ^ 2) * (-Real.log ‖h z‖) := fun z hz ↦ by
    rw [abs_of_pos hR₀_pos] at hz
    have h1 : poissonKernel 0 w z ≤ (R₀ + ‖w‖) / (R₀ - ‖w‖) := by
      rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
      simpa using re_herglotzRieszKernel_le hz hw_ball
    have hw_r : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw
    have h2 : (R₀ + ‖w‖) / (R₀ - ‖w‖) ≤ (R₀ + r) / (R₀ - r) :=
      div_le_div₀ (add_nonneg hR₀_pos.le hr_nonneg) (add_le_add_right hw_r R₀)
        (sub_pos.mpr hr_lt_R₀) (sub_le_sub_left hw_r R₀)
    have h3 : (R₀ + r) / (R₀ - r) ≤ (R' + r) / (R' - r) := by
      rw [show (R₀ + r) / (R₀ - r) = 1 + 2 * r / (R₀ - r) by
          field_simp [(sub_pos.mpr hr_lt_R₀).ne']; ring,
        show (R' + r) / (R' - r) = 1 + 2 * r / (R' - r) by
          field_simp [(sub_pos.mpr hr_lt_R').ne']; ring]
      gcongr
    have h4 : (R' + r) / (R' - r) = 2 + 8 * U ^ 2 / c ^ 2 := by
      have hsub : R' - r = c / 2 := by rw [hr_eq, hR'_eq]; ring
      rw [hsub, div_eq_iff (by positivity : c / 2 ≠ 0), hr_eq, hR'_eq]
      field_simp [hc.ne']; ring
    exact mul_le_mul_of_nonneg_right (h1.trans (h2.trans (h3.trans_eq h4)))
      (neg_nonneg.mpr (h_sphere z hz))
  have h_avg_mono := Real.circleAverage_mono h_ci_prod
    (h_ci_log.const_smul (a := 2 + 8 * U ^ 2 / c ^ 2)) h_pk_ub
  have h_avg_0 : Real.circleAverage (fun z ↦ -Real.log ‖h z‖) 0 R₀ = -Real.log ‖h 0‖ := by
    have hneg : (fun z : ℂ ↦ -Real.log ‖h z‖) = fun z ↦ (-1 : ℝ) • Real.log ‖h z‖ := by ext z; simp
    rw [hneg, Real.circleAverage_fun_smul, AnalyticOnNhd.circleAverage_log_norm_of_ne_zero
      (by simpa [abs_of_pos hR₀_pos] using h_an) (by simpa [abs_of_pos hR₀_pos] using h_ne)]
    simp
  have h_smul : Real.circleAverage ((2 + 8 * U ^ 2 / c ^ 2) • fun z ↦ -Real.log ‖h z‖) 0 R₀ =
      (2 + 8 * U ^ 2 / c ^ 2) * (-Real.log ‖h 0‖) := by
    rw [Real.circleAverage_smul, h_avg_0]; rfl
  have h_neg_log_h0 : -Real.log ‖h 0‖ ≤ Real.log (1 / p₀) := by rw [one_div, Real.log_inv]; linarith
  have h_mul := mul_le_mul_of_nonneg_left h_neg_log_h0 (by positivity : 0 ≤ 2 + 8 * U ^ 2 / c ^ 2)
  linarith [h_neg_pif, h_avg_mono, h_smul, h_mul]

private lemma order_eq_zero_of_notMem_divisor_support {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f univ) (hzU : z ∈ U) (h_ntop : meromorphicOrderAt f z ≠ ⊤)
    (hz : z ∉ (MeromorphicOn.divisor f U).support) : meromorphicOrderAt f z = 0 := by
  rw [Function.mem_support, MeromorphicOn.divisor_apply (hf.mono (subset_univ _)).meromorphicOn hzU,
    not_not] at hz
  lift meromorphicOrderAt f z to ℤ using h_ntop with k hk
  simpa using hz

/-- Vertical $L^1$ bound on `‖Complex.log (expSampleSum x m (c + i y))‖` over `[-U, U]`
when `x j ≥ 0` for `j < m` and a positive lower bound `p₀ ≤ pZero x m` holds. -/
theorem integral_norm_complexLog_expSampleSum_le {x : ℕ → ℝ} {m : ℕ} {c U p₀ : ℝ}
    (hm : 0 < m) (hx : ∀ j < m, 0 ≤ x j) (hc : 0 < c) (hU : 0 < U)
    (hp0 : 0 < p₀) (hp0_le : p₀ ≤ pZero x m) :
    ∫ y in (-U)..U, ‖Complex.log (expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (2 * U * (2 + 8 * U ^ 2 / c ^ 2) +
        (14 + 32 * U ^ 2 / c ^ 2) * (7 * c / 2 + 8 * U ^ 2 / c)) * Real.log (1 / p₀) +
        2 * U * Real.pi := by
  let a₀ : ℝ := c + 2 * U ^ 2 / c; let a : ℂ := (a₀ : ℂ)
  let f₀ : ℂ → ℂ := fun ζ ↦ expSampleSum x m (a + ζ)
  let r : ℝ := c / 4 + 2 * U ^ 2 / c
  let R' : ℝ := 3 * c / 4 + 2 * U ^ 2 / c
  let R'' : ℝ := 7 * c / 8 + 2 * U ^ 2 / c
  have hf₀_an : AnalyticOnNhd ℂ f₀ univ := fun ζ _ ↦
    (analyticOnNhd_expSampleSum x m (a + ζ) (mem_univ _)).comp (analyticAt_const.add analyticAt_id)
  have hf₀_zero_norm : p₀ ≤ ‖f₀ 0‖ :=
    (by simpa [f₀, a, a₀] using hp0_le.trans (re_expSampleSum_ofReal_ge x m a₀) :
      p₀ ≤ (f₀ 0).re).trans (Complex.re_le_norm (f₀ 0))
  have hf₀_zero_ne : f₀ 0 ≠ 0 := fun h0 ↦
    (lt_of_lt_of_le hp0 (by simpa [h0] using hf₀_zero_norm)).false
  have hf₀_norm_le : ∀ ζ ∈ closedBall (0 : ℂ) R'', ‖f₀ ζ‖ ≤ 1 := fun ζ hζ ↦ by
    refine norm_expSampleSum_le_one_aux hm hx ?_
    have hζ_re : -R'' ≤ ζ.re := by
      linarith [(abs_le.mp (Complex.abs_re_le_norm ζ)).1, mem_closedBall_zero_iff.mp hζ]
    rw [Complex.add_re, Complex.ofReal_re]; dsimp [a₀, R''] at *; linarith
  have hdiv_fin : (MeromorphicOn.divisor f₀ (closedBall 0 R'')).support.Finite :=
    (MeromorphicOn.divisor f₀ (closedBall 0 R'')).finiteSupport (isCompact_closedBall 0 R'')
  obtain ⟨R₀, hR₀_mem, hR₀_avoid⟩ :=
    ((Set.Ioo_infinite (by linarith : R' < R' + c / 16)).sdiff (hdiv_fin.image norm)).nonempty
  have hR'_lt_R₀ : R' < R₀ := hR₀_mem.1
  have hR₀_lt_R'' : R₀ < R'' := by have h := hR₀_mem.2; dsimp [R', R''] at *; linarith
  have hr_lt_R' : r < R' := by dsimp [r, R']; linarith
  have hR₀_pos : 0 < R₀ := (by dsimp [R']; positivity : 0 < R').trans hR'_lt_R₀
  have hr_lt_R₀ : r < R₀ := hr_lt_R'.trans hR'_lt_R₀
  have hUR₀ : U ≤ R₀ := le_trans (by
    dsimp [R']; rw [← sub_nonneg, show 3 * c / 4 + 2 * U ^ 2 / c - U =
      ((c - 2 * U) ^ 2 + 2 * c ^ 2 + 4 * U ^ 2) / (4 * c) by field_simp [hc.ne']; ring]
    positivity) hR'_lt_R₀.le
  have hf₀_mer : MeromorphicOn f₀ (closedBall 0 R₀) := (hf₀_an.mono (subset_univ _)).meromorphicOn
  have hf₀_ne_top : ∀ u : closedBall (0 : ℂ) R₀, meromorphicOrderAt f₀ u ≠ ⊤ :=
    (hf₀_mer.exists_meromorphicOrderAt_ne_top_iff_forall
      (isConnected_closedBall hR₀_pos.le)).mp
      ⟨⟨0, mem_closedBall_self hR₀_pos.le⟩, by
        simp [(hf₀_an 0 (mem_univ _)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2
          hf₀_zero_ne]⟩
  obtain ⟨h, D⟩ := hf₀_mer.exists_ecanonicalDecomp hf₀_ne_top
  have hdiv_nn : ∀ u : ℂ, (0 : ℝ) ≤ (MeromorphicOn.divisor f₀ (ball 0 R₀) u : ℝ) := fun u ↦ by
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf₀_an.mono (subset_univ _)) u
  have hf₀_sph_ord : ∀ z ∈ sphere (0 : ℂ) R₀, meromorphicOrderAt f₀ z = 0 := fun z hz ↦
    order_eq_zero_of_notMem_divisor_support hf₀_an
      (closedBall_subset_closedBall hR₀_lt_R''.le (sphere_subset_closedBall hz))
      (hf₀_ne_top ⟨z, sphere_subset_closedBall hz⟩)
      fun hmem ↦ hR₀_avoid ⟨z, hmem, mem_sphere_zero_iff_norm.mp hz⟩
  have hdiv_sph_zero : MeromorphicOn.divisor f₀ (sphere 0 R₀) = 0 := by
    ext u; rw [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
    by_cases hu : u ∈ sphere (0 : ℂ) R₀
    · rw [MeromorphicOn.divisor_apply (hf₀_an.mono (subset_univ _)).meromorphicOn hu,
        hf₀_sph_ord u hu]; rfl
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
  have hh_sph : ∀ z ∈ sphere (0 : ℂ) R₀, Real.log ‖h z‖ ≤ 0 := fun z hz ↦ by
    have hz_cb : z ∈ closedBall (0 : ℂ) R₀ := sphere_subset_closedBall hz
    have hz_ne : f₀ z ≠ 0 :=
      (hf₀_an z (mem_univ _)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp (hf₀_sph_ord z hz)
    rw [D.log_norm_eq hz_cb (hf₀_sph_ord z hz) hR₀_pos, hdiv_sph_zero,
      (hf₀_an z (mem_univ _)).meromorphicTrailingCoeffAt_of_ne_zero hz_ne]
    have hsum1 : ∑ᶠ i, (MeromorphicOn.divisor f₀ (ball 0 R₀) i) *
        Real.log ‖Complex.canonicalFactor R₀ i z‖ = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
      by_cases hi : i ∈ ball (0 : ℂ) R₀
      · rw [Complex.norm_canonicalFactor_eval_circle_eq_one hi hz, Real.log_one, mul_zero]
      · simp [hi]
    rw [hsum1, Function.locallyFinsuppWithin.coe_zero]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, finsum_zero, sub_zero, zero_add]
    exact Real.log_nonpos (norm_nonneg _)
      (hf₀_norm_le z (closedBall_subset_closedBall hR₀_lt_R''.le hz_cb))
  have hh_orig : Real.log p₀ ≤ Real.log ‖h 0‖ := by
    have h0_cb : (0 : ℂ) ∈ closedBall (0 : ℂ) R₀ := mem_closedBall_self hR₀_pos.le
    have h0_ord : meromorphicOrderAt f₀ 0 = 0 :=
      (hf₀_an 0 (mem_univ _)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hf₀_zero_ne
    rw [D.log_norm_eq h0_cb h0_ord hR₀_pos, hdiv_sph_zero, Function.locallyFinsuppWithin.coe_zero,
      (hf₀_an 0 (mem_univ _)).meromorphicTrailingCoeffAt_of_ne_zero hf₀_zero_ne]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, finsum_zero, sub_zero]
    have hsum_nn : 0 ≤ ∑ᶠ i, (MeromorphicOn.divisor f₀ (ball 0 R₀) i) *
        Real.log ‖Complex.canonicalFactor R₀ i 0‖ := by
      refine finsum_nonneg fun i ↦ ?_
      by_cases hi : (MeromorphicOn.divisor f₀ (ball 0 R₀)) i = 0
      · simp [hi]
      · have hi_ball : i ∈ ball (0 : ℂ) R₀ :=
          (MeromorphicOn.divisor f₀ (ball 0 R₀)).supportWithinDomain hi
        have hi_ne : (0 : ℂ) ≠ i := by
          rintro rfl
          exact hi (by rw [MeromorphicOn.divisor_apply
            (hf₀_an.mono (subset_univ _)).meromorphicOn hi_ball, h0_ord]; rfl)
        exact mul_nonneg (hdiv_nn i)
          (Real.log_nonneg (one_le_norm_canonicalFactor hi_ball h0_cb hi_ne))
    linarith [Real.log_le_log hp0 hf₀_zero_norm, hsum_nn]
  have h_poisson := poisson_nonvanishing_bound hc hR₀_pos hr_lt_R' hR'_lt_R₀ rfl rfl
    D.analyticOnNhd D.ne_zero hh_sph hh_orig
  have hjensen := jensen_divisor_bound_expSampleSum hc hp0 hR₀_pos hR₀_lt_R''
    (by have h := hR₀_mem.2; dsimp [R', R''] at *; linarith) rfl hf₀_an hf₀_zero_norm hf₀_zero_ne
    hf₀_norm_le
  let s : Finset ℂ := ((hf₀_an.mono (subset_univ _)).meromorphicOn.divisor_ball_support_finite
    (c := 0) (R := R₀)).toFinset
  have hs_mem : ∀ i, i ∈ s ↔ MeromorphicOn.divisor f₀ (ball 0 R₀) i ≠ 0 := fun i ↦ by simp [s]
  let badY : Set ℝ := (fun y : ℝ ↦ ((-2 * U ^ 2 / c : ℝ) : ℂ) + (y : ℂ) * Complex.I) ⁻¹'
    (MeromorphicOn.divisor f₀ (closedBall 0 R₀)).support ∪ Complex.im '' (s : Set ℂ)
  have hbad_fin : badY.Finite :=
    (Set.Finite.preimage (fun y₁ _ y₂ _ hy ↦ by
      simpa [Complex.add_im] using congrArg Complex.im hy)
      ((MeromorphicOn.divisor f₀ (closedBall 0 R₀)).finiteSupport
        (isCompact_closedBall 0 R₀))).union (s.finite_toSet.image Complex.im)
  have h_sum_int : ∀ i ∈ s,
      IntervalIntegrable (fun y : ℝ ↦ Real.log (2 * R₀ / |y - i.im|)) volume (-U) U :=
    fun i hi ↦ (integral_log_two_mul_div_abs_sub_le hR₀_pos hU hUR₀
      ((Complex.abs_im_le_norm i).trans (mem_ball_zero_iff.mp
        ((MeromorphicOn.divisor f₀ (ball 0 R₀)).supportWithinDomain ((hs_mem i).mp hi))).le)).1
  have h_fin_sum_int : IntervalIntegrable
      (fun y : ℝ ↦ ∑ i ∈ s, (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ) *
        Real.log (2 * R₀ / |y - i.im|)) volume (-U) U := by
    convert IntervalIntegrable.sum s fun i hi ↦
      (h_sum_int i hi).const_mul (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ) using 1
    ext y; simp
  have h_rhs_int : IntervalIntegrable
      (fun y : ℝ ↦ (2 + 8 * U ^ 2 / c ^ 2) * Real.log (1 / p₀) +
        (∑ i ∈ s, (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ) *
          Real.log (2 * R₀ / |y - i.im|)) + Real.pi) volume (-U) U :=
    (intervalIntegrable_const.add h_fin_sum_int).add intervalIntegrable_const
  have h_ptwise : ∀ᵐ (y : ℝ) ∂volume.restrict (Icc (-U) U),
      ‖Complex.log (expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        (2 + 8 * U ^ 2 / c ^ 2) * Real.log (1 / p₀) +
          (∑ i ∈ s, (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ) *
            Real.log (2 * R₀ / |y - i.im|)) + Real.pi := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (hbad_fin.measure_zero volume))] with y hy hy_good
    let ζ : ℂ := ((-2 * U ^ 2 / c : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hζ_ri : ζ.re = -2 * U ^ 2 / c ∧ ζ.im = y := by
      dsimp [ζ]; simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add, mul_one, and_self]
    have haζ : a + ζ = (c : ℂ) + (y : ℂ) * Complex.I := by dsimp [a, a₀, ζ]; push_cast; ring
    have hζ_r : ζ ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (by dsimp [r]; positivity),
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hζ_ri.1, hζ_ri.2]
      have hy_sq : y ^ 2 ≤ U ^ 2 := sq_le_sq' (by linarith [hy.1]) hy.2
      have hr_sq : r ^ 2 = c ^ 2 / 16 + U ^ 2 + (-2 * U ^ 2 / c) ^ 2 := by
        dsimp [r]; field_simp [hc.ne']; ring
      nlinarith [sq_pos_of_pos hc]
    have hζ_cb : ζ ∈ closedBall (0 : ℂ) R₀ := closedBall_subset_closedBall hr_lt_R₀.le hζ_r
    have hζ_ord : meromorphicOrderAt f₀ ζ = 0 :=
      order_eq_zero_of_notMem_divisor_support hf₀_an hζ_cb (hf₀_ne_top ⟨ζ, hζ_cb⟩)
        fun hmem ↦ hy_good (Or.inl hmem)
    have hf₀_ne : f₀ ζ ≠ 0 :=
      (hf₀_an ζ (mem_univ _)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hζ_ord
    have hlog_eq := D.log_norm_eq hζ_cb hζ_ord hR₀_pos
    rw [hdiv_sph_zero, Function.locallyFinsuppWithin.coe_zero,
      (hf₀_an ζ (mem_univ _)).meromorphicTrailingCoeffAt_of_ne_zero hf₀_ne] at hlog_eq
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, finsum_zero, sub_zero] at hlog_eq
    have h_abs_log : |Real.log ‖f₀ ζ‖| = -Real.log ‖f₀ ζ‖ :=
      abs_of_nonpos (Real.log_nonpos (norm_nonneg _)
        (hf₀_norm_le ζ (closedBall_subset_closedBall hR₀_lt_R''.le hζ_cb)))
    have h_neg_log : -Real.log ‖f₀ ζ‖ =
        -Real.log ‖h ζ‖ + ∑ i ∈ s, (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ) *
          Real.log ‖Complex.canonicalFactor R₀ i ζ‖ := by
      have hfin : ∑ᶠ i, (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ) *
          Real.log ‖Complex.canonicalFactor R₀ i ζ‖ =
          ∑ i ∈ s, (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ) *
            Real.log ‖Complex.canonicalFactor R₀ i ζ‖ := by
        refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
        rw [Finset.mem_coe, hs_mem]; intro h0; simp [h0] at hi
      linarith
    have h_cf_ub : ∀ i ∈ s,
        (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ) *
          Real.log ‖Complex.canonicalFactor R₀ i ζ‖ ≤
        (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ) * Real.log (2 * R₀ / |y - i.im|) := by
      intro i hi
      have hi_ball : i ∈ ball (0 : ℂ) R₀ :=
        (MeromorphicOn.divisor f₀ (ball 0 R₀)).supportWithinDomain ((hs_mem i).mp hi)
      have hy_im : y ≠ i.im := fun heq ↦ hy_good (Or.inr ⟨i, hi, heq.symm⟩)
      have hζi : ζ ≠ i := fun heq ↦ hy_im (hζ_ri.2 ▸ congrArg Complex.im heq)
      refine mul_le_mul_of_nonneg_left (Real.log_le_log
        (norm_pos_iff.mpr (Complex.canonicalFactor_ne_zero hi_ball hζ_cb hζi)) ?_) (hdiv_nn i)
      rw [Complex.canonicalFactor_apply, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hR₀_pos.le]
      have hnum : ‖(R₀ : ℂ) ^ 2 - starRingEnd ℂ i * ζ‖ ≤ 2 * R₀ ^ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le, norm_mul,
          Complex.norm_conj]
        calc R₀ ^ 2 + ‖i‖ * ‖ζ‖
            ≤ R₀ ^ 2 + R₀ * R₀ := by
              gcongr
              · exact (mem_ball_zero_iff.mp hi_ball).le
              · exact mem_closedBall_zero_iff.mp hζ_cb
          _ = 2 * R₀ ^ 2 := by ring
      have hden : R₀ * |y - i.im| ≤ R₀ * ‖ζ - i‖ := mul_le_mul_of_nonneg_left (by
        simpa [Complex.sub_im, hζ_ri.2] using Complex.abs_im_le_norm (ζ - i)) hR₀_pos.le
      exact (div_le_div₀ (by positivity) hnum
        (mul_pos hR₀_pos (abs_pos.mpr (sub_ne_zero.mpr hy_im))) hden).trans_eq
        (by field_simp [hR₀_pos.ne'])
    have hlog_cpx := norm_complexLog_le (f₀ ζ)
    have h_sum_le := Finset.sum_le_sum h_cf_ub
    have h_p := (h_poisson ζ hζ_r).2
    rw [(show expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) = f₀ ζ by dsimp [f₀]; rw [haζ])]
    linarith
  have h_mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -U ≤ U)
    (intervalIntegrable_norm_complexLog_expSampleSum x m c U) h_rhs_int h_ptwise
  have h_rhs_eval : ∫ y in (-U)..U,
      ((2 + 8 * U ^ 2 / c ^ 2) * Real.log (1 / p₀) +
        (∑ i ∈ s, (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ) *
          Real.log (2 * R₀ / |y - i.im|)) + Real.pi) =
      2 * U * (2 + 8 * U ^ 2 / c ^ 2) * Real.log (1 / p₀) +
        (∑ i ∈ s, (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ) *
          ∫ y in (-U)..U, Real.log (2 * R₀ / |y - i.im|)) + 2 * U * Real.pi := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add h_fin_sum_int)
      intervalIntegrable_const,
      intervalIntegral.integral_add intervalIntegrable_const h_fin_sum_int,
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      intervalIntegral_finset_sum_mul s _ _ (-U) U h_sum_int]
    ring
  have hlog_nn : 0 ≤ Real.log (1 / p₀) :=
    Real.log_nonneg ((one_le_div hp0).mpr (hp0_le.trans (pZero_le_one x m)))
  have h_sum_div : (∑ i ∈ s, (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ) *
      ∫ y in (-U)..U, Real.log (2 * R₀ / |y - i.im|)) ≤
      (14 + 32 * U ^ 2 / c ^ 2) * (7 * c / 2 + 8 * U ^ 2 / c) * Real.log (1 / p₀) := by
    have h_term : ∑ i ∈ s, (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ) *
        ∫ y in (-U)..U, Real.log (2 * R₀ / |y - i.im|) ≤
        (∑ i ∈ s, (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ)) * (4 * R₀) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (integral_log_two_mul_div_abs_sub_le hR₀_pos hU hUR₀ ((Complex.abs_im_le_norm i).trans
          (mem_ball_zero_iff.mp ((MeromorphicOn.divisor f₀ (ball 0 R₀)).supportWithinDomain
            ((hs_mem i).mp hi))).le)).2 (hdiv_nn i)
    let t_cb : Finset ℂ := ((MeromorphicOn.divisor f₀ (closedBall 0 R₀)).finiteSupport
      (isCompact_closedBall 0 R₀)).toFinset
    have h_card : ∑ i ∈ s, (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ) ≤
        ∑ᶠ u, (MeromorphicOn.divisor f₀ (closedBall 0 R₀) u : ℝ) := by
      have hs_sub : s ⊆ t_cb := fun i hi ↦ by
        have hi_ball : i ∈ ball (0 : ℂ) R₀ :=
          (MeromorphicOn.divisor f₀ (ball 0 R₀)).supportWithinDomain ((hs_mem i).mp hi)
        have hi_nz : MeromorphicOn.divisor f₀ (ball 0 R₀) i ≠ 0 := (hs_mem i).mp hi
        rw [MeromorphicOn.divisor_apply (hf₀_an.mono (subset_univ _)).meromorphicOn hi_ball,
          ← MeromorphicOn.divisor_apply (hf₀_an.mono (subset_univ _)).meromorphicOn
            (ball_subset_closedBall hi_ball)] at hi_nz
        simpa [t_cb] using hi_nz
      rw [finsum_eq_sum_of_support_subset _ (s := t_cb) fun u hu ↦ by
        simp only [Finset.mem_coe, t_cb, Set.Finite.mem_toFinset, Function.mem_support, ne_eq]
        intro h0; exact hu (by simp [h0])]
      calc
        ∑ i ∈ s, (MeromorphicOn.divisor f₀ (ball 0 R₀) i : ℝ)
            = ∑ i ∈ s, (MeromorphicOn.divisor f₀ (closedBall 0 R₀) i : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ by
                have hi_ball := (MeromorphicOn.divisor f₀ (ball 0 R₀)).supportWithinDomain
                  ((hs_mem i).mp hi)
                rw [MeromorphicOn.divisor_apply (hf₀_an.mono (subset_univ _)).meromorphicOn hi_ball,
                  MeromorphicOn.divisor_apply (hf₀_an.mono (subset_univ _)).meromorphicOn
                    (ball_subset_closedBall hi_ball)]
        _ ≤ ∑ i ∈ t_cb, (MeromorphicOn.divisor f₀ (closedBall 0 R₀) i : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun u _ _ ↦ by
              exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg
                (hf₀_an.mono (subset_univ _)) u
    have h4R : 4 * R₀ ≤ 7 * c / 2 + 8 * U ^ 2 / c := by
      have : 4 * R'' = 7 * c / 2 + 8 * U ^ 2 / c := by dsimp [R'']; ring
      linarith
    exact ((h_term.trans (mul_le_mul_of_nonneg_right h_card (by positivity))).trans
      (mul_le_mul hjensen h4R (by positivity) (mul_nonneg (by positivity) hlog_nn))).trans_eq
      (by ring)
  linarith

/-!
## Vertical Kernel and Exponential Tail Estimates
-/

/-- Algebraic-logarithmic upper bound on the vertical integral of `(c ^ 2 + y ^ 2) ^ (-1 / 2)`
over `[-U, U]`. -/
theorem integral_inv_sqrt_add_sq_le {c U : ℝ} (hc : 0 < c) (hU : 0 ≤ U) :
    ∫ y in (-U)..U, (Real.sqrt (c ^ 2 + y ^ 2))⁻¹ ≤ 2 + 2 * Real.log (1 + U / c) := by
  let F : ℝ → ℝ := fun y ↦ Real.log (y + Real.sqrt (c ^ 2 + y ^ 2))
  have hpos : ∀ y : ℝ, 0 < y + Real.sqrt (c ^ 2 + y ^ 2) := fun y ↦ by
    linarith [Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos hc] : (-y) ^ 2 < c ^ 2 + y ^ 2)]
  have hderiv : ∀ y : ℝ, HasDerivAt F ((Real.sqrt (c ^ 2 + y ^ 2))⁻¹) y := fun y ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ c ^ 2 + x ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_id' y).pow 2).const_add (c ^ 2)
    have hsum_pos : 0 < c ^ 2 + y ^ 2 := by positivity
    have h3 : HasDerivAt (fun x : ℝ ↦ x + Real.sqrt (c ^ 2 + x ^ 2))
        (1 + 1 / (2 * Real.sqrt (c ^ 2 + y ^ 2)) * (2 * y)) y :=
      (hasDerivAt_id' y).add ((Real.hasDerivAt_sqrt hsum_pos.ne').comp y h1)
    have hsqrt_pos : 0 < Real.sqrt (c ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hsum_pos
    exact (h3.log (hpos y).ne').congr_deriv (by field_simp [hsqrt_pos.ne', (hpos y).ne']; ring)
  have hint : IntervalIntegrable (fun y : ℝ ↦ (Real.sqrt (c ^ 2 + y ^ 2))⁻¹) volume (-U) U :=
    (Continuous.inv₀ (by fun_prop)
      fun y ↦ (Real.sqrt_pos.mpr (by positivity)).ne').intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y) hint]
  have h_eq : F U - F (-U) = 2 * Real.log ((U + Real.sqrt (c ^ 2 + U ^ 2)) / c) := by
    dsimp [F]
    have hS_sq : (Real.sqrt (c ^ 2 + U ^ 2)) ^ 2 = c ^ 2 + U ^ 2 := Real.sq_sqrt (by positivity)
    have h_rat : (U + Real.sqrt (c ^ 2 + U ^ 2)) / (-U + Real.sqrt (c ^ 2 + (-U) ^ 2)) =
        ((U + Real.sqrt (c ^ 2 + U ^ 2)) / c) ^ 2 := by
      rw [neg_sq]
      have hden_ne : -U + Real.sqrt (c ^ 2 + U ^ 2) ≠ 0 := by simpa [neg_sq] using (hpos (-U)).ne'
      field_simp [hc.ne', hden_ne]; nlinarith [hS_sq]
    rw [← Real.log_div (hpos U).ne' (hpos (-U)).ne', h_rat, Real.log_pow]; ring
  have h_sqrt_le : Real.sqrt (c ^ 2 + U ^ 2) ≤ c + U :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h_arg_le : (U + Real.sqrt (c ^ 2 + U ^ 2)) / c ≤ 2 * (1 + U / c) := by
    rw [(show 2 * (1 + U / c) = (2 * c + 2 * U) / c by field_simp [hc.ne'])]
    exact div_le_div_of_nonneg_right (by linarith) hc.le
  have h_log_bd : Real.log ((U + Real.sqrt (c ^ 2 + U ^ 2)) / c) ≤ 1 + Real.log (1 + U / c) := by
    calc
      Real.log ((U + Real.sqrt (c ^ 2 + U ^ 2)) / c)
          ≤ Real.log (2 * (1 + U / c)) := Real.log_le_log (div_pos (hpos U) hc) h_arg_le
      _ = Real.log 2 + Real.log (1 + U / c) := Real.log_mul two_ne_zero (by positivity)
      _ ≤ 1 + Real.log (1 + U / c) := by linarith [Real.log_le_sub_one_of_pos two_pos]
  linarith [h_eq, h_log_bd]

/-- Dominated convergence vanishing of `∫ y, exp (-c * y) ∂ν` as `c → ∞` for any probability
measure `ν` supported on `(0, ∞)`. -/
theorem tendsto_integral_exp_neg_mul_atTop {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) :
    Tendsto (fun c : ℝ ↦ ∫ y : ℝ, Real.exp (-c * y) ∂ν) atTop (𝓝 0) := by
  have hν_pos : ∀ᵐ y ∂ν, 0 < y := by rw [ae_iff]; convert hν0 using 2; ext y; simp
  have h_lim : ∀ᵐ y ∂ν, Tendsto (fun c : ℝ ↦ Real.exp (-c * y)) atTop (𝓝 0) := by
    filter_upwards [hν_pos] with y hy
    rw [(show (fun c : ℝ ↦ Real.exp (-c * y)) = Real.exp ∘ fun c : ℝ ↦ -(c * y) by
      ext c; simp [neg_mul])]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_id.atTop_mul_const hy))
  have h_meas : ∀ᶠ c : ℝ in atTop, AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-c * y)) ν :=
    Eventually.of_forall fun _ ↦ (Continuous.aestronglyMeasurable (by fun_prop))
  have h_bound : ∀ᶠ c : ℝ in atTop, ∀ᵐ y ∂ν, ‖Real.exp (-c * y)‖ ≤ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
    filter_upwards [hν_pos] with y hy
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  simpa using tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    h_meas h_bound (integrable_const _) h_lim

/-- Closed-form exponential tail integral `∫ t in Ioi t0, exp (-c * t) = exp (-c * t0) / c`
for `0 < c`. -/
theorem integral_Ioi_exp_neg_mul_eq {c : ℝ} (hc : 0 < c) (t0 : ℝ) :
    ∫ t in Set.Ioi t0, Real.exp (-c * t) = Real.exp (-c * t0) / c := by
  rw [integral_exp_mul_Ioi (a := -c) (by linarith) t0, neg_div_neg_eq]

/-- Exponential tail upper bound `∫ t in Ioi t0, exp (-c * t) ≤ exp (-c * t0) / c`
for `0 < c`. -/
theorem integral_Ioi_exp_neg_sub_le_inv_mul {c t0 : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi t0, Real.exp (-c * t) ≤ Real.exp (-c * t0) / c :=
  (integral_Ioi_exp_neg_mul_eq hc t0).le

end LaplaceTransform
