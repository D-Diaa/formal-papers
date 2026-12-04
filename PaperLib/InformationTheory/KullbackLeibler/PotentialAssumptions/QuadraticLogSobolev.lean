module

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import TauCeti.Probability.Concentration.Poincare.LogSobolev

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.Tilted
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Real

/-!
# Quadratic Gibbs Logarithmic Sobolev Inequality

Analytic proof of the logarithmic Sobolev inequality with sharp constant `1 / (2 * a)` for
the quadratic Gibbs measure `MeasureTheory.gibbsMeasure volume a (fun x ↦ ‖x‖ ^ 2)` (`a > 0`)
on a finite-dimensional real inner product space `E`, proved via the Prékopa–Leindler
inequality and smooth cutoff approximation under standard Lean axioms.

## Main definitions

None (`MeasureTheory.gibbsMeasure` is imported from
`PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy`, and
`MeasureTheory.Measure.LogSobolevInequality` is imported from
`TauCeti.Probability.Concentration.Poincare.LogSobolev`).

## Main results

- `PaperLib.InformationTheory.integrable_exp_neg_mul_norm_sq`: integrability of
  `x ↦ Real.exp (-a * ‖x‖ ^ 2)` against `volume` on `E` for `a > 0`.
- `PaperLib.InformationTheory.logSobolevInequality_gibbsMeasure_norm_sq`: logarithmic Sobolev
  inequality with constant `1 / (2 * a)` for the quadratic Gibbs measure
  `MeasureTheory.gibbsMeasure volume a (fun x ↦ ‖x‖ ^ 2)`.

## References

- A. Prékopa, "On logarithmic concave measures and functions", *Acta Sci. Math. (Szeged)* 34
  (1973), 335–343.
- L. Leindler, "On a certain converse of Hölder's inequality. II", *Acta Sci. Math. (Szeged)*
  33 (1972), 217–223.
- S. G. Bobkov, M. Ledoux, "From Brunn-Minkowski to Brascamp-Lieb and to logarithmic Sobolev
  inequalities", *Geom. Funct. Anal.* 10 (2000), 1028–1052.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-- On a finite-dimensional real inner product space `E`, `x ↦ Real.exp (-a * ‖x‖ ^ 2)` is
integrable against `volume` for every `a > 0`. -/
theorem integrable_exp_neg_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E ↦ Real.exp (-a * ‖x‖ ^ 2)) volume := by
  have hlin (x : E) : ‖x‖ - 1 / (4 * a) ≤ a * ‖x‖ ^ 2 := by
    have hsq : 0 ≤ a * (‖x‖ - 1 / (2 * a)) ^ 2 := by positivity
    have heq : a * (‖x‖ - 1 / (2 * a)) ^ 2 = a * ‖x‖ ^ 2 - ‖x‖ + 1 / (4 * a) := by
      field_simp [ha.ne']; ring
    linarith
  refine ((TauCeti.integrable_exp_neg_mul_norm (volume : Measure E) one_pos).const_mul
    (Real.exp (1 / (4 * a)))).mono'
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hlin x])

private lemma norm_sq_convex_combination {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (θ : ℝ) (x y : E) :
    (1 - θ) * ‖x‖ ^ 2 + θ * ‖y‖ ^ 2 =
      ‖(1 - θ) • x + θ • y‖ ^ 2 + (1 - θ) * θ * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  ring

private lemma taylor_second_order_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {M₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₂ : ∀ y : E, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ M₂) (z w : E) {s : ℝ} (hs : 0 ≤ s) :
    φ (z + s • w) ≤ φ z + s * fderiv ℝ φ z w + (M₂ / 2) * s ^ 2 * ‖w‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ z + t • w
  let F : ℝ → ℝ := fun t ↦ φ z + t * fderiv ℝ φ z w + (M₂ / 2) * t ^ 2 * ‖w‖ ^ 2 - φ (γ t)
  let F' : ℝ → ℝ := fun t ↦ fderiv ℝ φ z w + M₂ * t * ‖w‖ ^ 2 - fderiv ℝ φ (γ t) w
  have hγ (t : ℝ) : HasDerivAt γ w t :=
    (((hasDerivAt_id' t).smul_const w).const_add z).congr_deriv (one_smul ℝ w)
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hF_deriv (t : ℝ) : HasDerivAt F (F' t) t :=
    ((((((hasDerivAt_id t).mul_const (fderiv ℝ φ z w)).const_add (φ z)).add
      ((((hasDerivAt_id t).pow 2).const_mul (M₂ / 2)).mul_const (‖w‖ ^ 2))).sub
      ((hφ1 (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t))).congr_deriv
      (by dsimp [F']; simp only [pow_one, mul_one]; ring))
  have hF'_deriv (t : ℝ) : HasDerivAt F' (M₂ * ‖w‖ ^ 2 - fderiv ℝ (fderiv ℝ φ) (γ t) w w) t :=
    (((((hasDerivAt_id t).const_mul M₂).mul_const (‖w‖ ^ 2)).const_add (fderiv ℝ φ z w)).sub
      ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t
        ((hφ2 (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)))).congr_deriv (by simp)
  have hF'_mono : MonotoneOn F' (Icc 0 s) := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
    (fun t _ ↦ (hF'_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hF'_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
      rw [(hF'_deriv t).deriv]
      have hb : fderiv ℝ (fderiv ℝ φ) (γ t) w w ≤ M₂ * ‖w‖ ^ 2 :=
        ((Real.le_norm_self _).trans (ContinuousLinearMap.le_opNorm _ w)).trans
          ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg w)).trans
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM₂ (γ t)) (norm_nonneg w))
              (norm_nonneg w)).trans_eq (by ring)))
      linarith
  have hF_mono : MonotoneOn F (Icc 0 s) := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
    (fun t _ ↦ (hF_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hF_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hF_deriv t).deriv]
      simpa [F', γ] using hF'_mono (left_mem_Icc.mpr hs) (interior_subset ht) (interior_subset ht).1
  have hFs := hF_mono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  dsimp [F, γ] at hFs
  simp only [zero_mul, zero_pow two_ne_zero, mul_zero, add_zero, zero_smul, sub_self] at hFs
  linarith

private lemma abs_log_le_max {ε M₀ y : ℝ} (hε : 0 < ε) (hlow : ε ^ 2 ≤ y) (hupp : y ≤ M₀) :
    |Real.log y| ≤ max |Real.log (ε ^ 2)| |Real.log M₀| :=
  abs_le.mpr
    ⟨(neg_le_neg (le_max_left _ _)).trans
        ((neg_abs_le _).trans (Real.log_le_log (sq_pos_of_pos hε) hlow)),
      (Real.log_le_log (lt_of_lt_of_le (sq_pos_of_pos hε) hlow) hupp).trans
        ((le_abs_self _).trans (le_max_right _ _))⟩

private lemma pl_norm_sq_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {a : ℝ} (ha : 0 < a)
    {g : E → ℝ} {ε M₀ M₁ M₂ : ℝ} (hε : 0 < ε) (hg_low : ∀ x, ε ^ 2 ≤ g x)
    (hg_upp : ∀ x, g x ≤ M₀) (hφ_c2 : ContDiff ℝ 2 (fun x ↦ Real.log (g x)))
    (hM₁ : ∀ x, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ M₁)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x‖ ≤ M₂)
    {θ : ℝ} (hθ_pos : 0 < θ)
    (hθ_ball : θ ∈ Metric.ball (0 : ℝ) (min (1 / 2 : ℝ) ((2 * a) / (2 * (M₂ + 1))))) :
    let μ := MeasureTheory.gibbsMeasure volume a (fun x : E ↦ ‖x‖ ^ 2)
    let A := fun t : ℝ ↦ t / (2 * (2 * a - M₂ * t))
    (∫ x, g x ∂μ) ^ (1 - θ) ≤
      ∫ z, Real.exp ((1 - θ) * (Real.log (g z) + A θ * ‖fderiv ℝ (fun y ↦ Real.log (g y)) z‖ ^ 2))
        ∂μ := by
  let μ := MeasureTheory.gibbsMeasure volume a (fun x : E ↦ ‖x‖ ^ 2)
  let φ := fun x : E ↦ Real.log (g x)
  let lam := 2 * a
  let θ₁ := min (1 / 2 : ℝ) (lam / (2 * (M₂ + 1)))
  let A := fun t : ℝ ↦ t / (2 * (lam - M₂ * t))
  let F := fun t z ↦ Real.exp ((1 - t) * (φ z + A t * ‖fderiv ℝ φ z‖ ^ 2))
  have hexpU : Integrable (fun x : E ↦ Real.exp (-(a * ‖x‖ ^ 2))) volume := by
    simpa only [neg_mul] using integrable_exp_neg_mul_norm_sq (E := E) ha
  have _ : IsProbabilityMeasure μ := MeasureTheory.isProbabilityMeasure_gibbsMeasure hexpU
  let Z : ℝ := ∫ x : E, Real.exp (-(a * ‖x‖ ^ 2)) ∂volume
  have hZ_pos : 0 < Z := integral_exp_pos hexpU
  have hg_pos (x : E) : 0 < g x := lt_of_lt_of_le (sq_pos_of_pos hε) (hg_low x)
  have hφ_exp (x : E) : Real.exp (φ x) = g x := Real.exp_log (hg_pos x)
  have hg_cont : Continuous g := by
    rw [show g = fun x ↦ Real.exp (φ x) from funext fun x ↦ (hφ_exp x).symm]
    exact Real.continuous_exp.comp hφ_c2.continuous
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hM₂ 0)
  have hlam : 0 < lam := by positivity
  have hθ₁_pos : 0 < θ₁ := by dsimp [θ₁]; positivity
  have hlam_sub : lam / 2 < lam - M₂ * θ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hθ_ball
    have h2 : M₂ * |θ| < lam / 2 := (mul_le_mul_of_nonneg_left
      (hθ_ball.trans_le (min_le_right _ _)).le hM₂_nn).trans_lt (by
        calc M₂ * (lam / (2 * (M₂ + 1))) < (M₂ + 1) * (lam / (2 * (M₂ + 1))) := by gcongr; linarith
          _ = lam / 2 := by field_simp [(by positivity : M₂ + 1 ≠ 0)])
    linarith [neg_le_abs θ, mul_le_mul_of_nonneg_left (le_abs_self θ) hM₂_nn, le_abs_self (M₂ * θ)]
  have hθ_lt1 : θ < 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hθ_ball
    exact (le_abs_self θ).trans_lt (hθ_ball.trans_le ((min_le_left _ _).trans (by norm_num)))
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hlamθ : 0 < lam - M₂ * θ := (by positivity : 0 < lam / 2).trans hlam_sub
  have hg_int_pos : 0 < ∫ x, g x ∂μ := (sq_pos_of_pos hε).trans_le
    ((by simp : ∫ _, ε ^ 2 ∂μ = ε ^ 2).symm.trans_le (integral_mono (integrable_const _)
      (Integrable.of_bound hg_cont.aestronglyMeasurable M₀
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_pos (hg_pos x)]; exact hg_upp x))
      hg_low))
  let L₀ : ℝ := max |Real.log (ε ^ 2)| |Real.log M₀|
  have hφ_bdd (x : E) : |φ x| ≤ L₀ := abs_log_le_max hε (hg_low x) (hg_upp x)
  let f₁ : E → ℝ := fun x ↦ g x * Real.exp (-(a * ‖x‖ ^ 2))
  let f₂ : E → ℝ := fun y ↦ Real.exp (-(a * ‖y‖ ^ 2))
  let h_θ : E → ℝ := fun z ↦ Real.exp (-(a * ‖z‖ ^ 2)) * F θ z
  have hpt (x y : E) : f₁ x ^ (1 - θ) * f₂ y ^ θ ≤ h_θ ((1 - θ) • x + θ • y) := by
    let z : E := (1 - θ) • x + θ • y; let w : E := x - y
    have hxz : x = z + θ • w := by dsimp [z, w]; module
    have hconv_id := norm_sq_convex_combination θ x y
    have hφ_tay := taylor_second_order_upper hφ_c2 hM₂ z w hθ_pos.le
    rw [← hxz] at hφ_tay
    have hlin : fderiv ℝ φ z w ≤ ‖fderiv ℝ φ z‖ * ‖w‖ :=
      (Real.le_norm_self _).trans (ContinuousLinearMap.le_opNorm _ w)
    have hcomp_sq : ‖fderiv ℝ φ z‖ * ‖w‖ - ((lam - M₂ * θ) / 2) * ‖w‖ ^ 2 ≤
        ‖fderiv ℝ φ z‖ ^ 2 / (2 * (lam - M₂ * θ)) := by
      have hsq : 0 ≤ ((lam - M₂ * θ) / 2) * (‖w‖ - ‖fderiv ℝ φ z‖ / (lam - M₂ * θ)) ^ 2 := by
        positivity
      have heq : ((lam - M₂ * θ) / 2) * (‖w‖ - ‖fderiv ℝ φ z‖ / (lam - M₂ * θ)) ^ 2 =
          ‖fderiv ℝ φ z‖ ^ 2 / (2 * (lam - M₂ * θ)) -
            (‖fderiv ℝ φ z‖ * ‖w‖ - ((lam - M₂ * θ) / 2) * ‖w‖ ^ 2) := by
        field_simp [hlamθ.ne']; ring
      linarith
    have h1 : (1 - θ) * φ x ≤ (1 - θ) *
        (φ z + θ * (‖fderiv ℝ φ z‖ * ‖w‖) + (M₂ / 2) * θ ^ 2 * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hφ_tay, hlin]) h1θ_pos.le
    have h2 : -((1 - θ) * (a * ‖x‖ ^ 2) + θ * (a * ‖y‖ ^ 2)) ≤
        -(a * ‖z‖ ^ 2) - (lam / 2) * (1 - θ) * θ * ‖w‖ ^ 2 := by
      have ha_id : a * ((1 - θ) * ‖x‖ ^ 2 + θ * ‖y‖ ^ 2) =
          a * (‖(1 - θ) • x + θ • y‖ ^ 2 + (1 - θ) * θ * ‖x - y‖ ^ 2) :=
        congrArg (a * ·) hconv_id
      dsimp [z, w, lam]
      linarith
    have h3 : (1 - θ) * (θ * (‖fderiv ℝ φ z‖ * ‖w‖) + (M₂ / 2) * θ ^ 2 * ‖w‖ ^ 2) -
        (lam / 2) * (1 - θ) * θ * ‖w‖ ^ 2 =
        ((1 - θ) * θ) * (‖fderiv ℝ φ z‖ * ‖w‖ - ((lam - M₂ * θ) / 2) * ‖w‖ ^ 2) := by ring
    have h4 : ((1 - θ) * θ) * (‖fderiv ℝ φ z‖ ^ 2 / (2 * (lam - M₂ * θ))) =
        (1 - θ) * (A θ * ‖fderiv ℝ φ z‖ ^ 2) := by dsimp [A]; ring
    have h5 := mul_le_mul_of_nonneg_left hcomp_sq (mul_nonneg h1θ_pos.le hθ_pos.le)
    rw [show f₁ x = Real.exp (φ x - a * ‖x‖ ^ 2) by
        simp only [f₁, Real.exp_sub, hφ_exp, div_eq_mul_inv, Real.exp_neg],
      show h_θ z = Real.exp (-(a * ‖z‖ ^ 2) + (1 - θ) * (φ z + A θ * ‖fderiv ℝ φ z‖ ^ 2)) by
        simp only [h_θ, F, Real.exp_add]]
    dsimp only [f₂]; rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hgrad_cont : Continuous (fun z ↦ ‖fderiv ℝ φ z‖ ^ 2) :=
    ((hφ_c2.continuous_fderiv (by simp)).norm).pow 2
  obtain ⟨Cθ, hCθ⟩ : ∃ Cθ, ∀ z, F θ z ≤ Cθ := by
    refine ⟨Real.exp (L₀ + (θ₁ / lam) * M₁ ^ 2), fun z ↦ Real.exp_le_exp.mpr ?_⟩
    have h0 : |θ| < θ₁ := by
      simpa only [Real.dist_eq, sub_zero] using Metric.mem_ball.mp hθ_ball
    have hA_le : |A θ| ≤ θ₁ / lam := by
      dsimp [A]; rw [abs_div, abs_of_pos (by linarith : 0 < 2 * (lam - M₂ * θ))]
      exact div_le_div₀ hθ₁_pos.le h0.le hlam (by linarith)
    have hinner : φ z + A θ * ‖fderiv ℝ φ z‖ ^ 2 ≤ L₀ + (θ₁ / lam) * M₁ ^ 2 := by
      linarith [(le_abs_self _).trans (hφ_bdd z), mul_le_mul ((le_abs_self _).trans hA_le)
        (pow_le_pow_left₀ (norm_nonneg _) (hM₁ z) 2) (sq_nonneg _) (by positivity)]
    exact (mul_le_mul_of_nonneg_left hinner h1θ_pos.le).trans
      ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq (one_mul _))
  have hh_int : Integrable h_θ volume :=
    (hexpU.const_mul Cθ).mono'
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)).neg).mul
        (Real.continuous_exp.comp (continuous_const.mul (hφ_c2.continuous.add
          (continuous_const.mul hgrad_cont))))).aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)), mul_comm Cθ]
        exact mul_le_mul_of_nonneg_left (hCθ z) (Real.exp_pos _).le)
  have hPL := Measure.integral_rpow_mul_integral_rpow_le_integral (volume : Measure E)
    hθ_pos.le hθ_lt1.le hh_int (fun x ↦ mul_nonneg (hg_pos x).le (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le) hpt
  have h_tilt (w : E → ℝ) : ∫ z, w z * Real.exp (-(a * ‖z‖ ^ 2)) ∂volume = Z * ∫ z, w z ∂μ := by
    have hit : ∫ z, w z ∂μ = ∫ z, (Real.exp (-(a * ‖z‖ ^ 2)) / Z) * w z ∂volume := by
      simpa [μ, MeasureTheory.gibbsMeasure_def, Z, smul_eq_mul] using
        integral_tilted (μ := (volume : Measure E)) (fun x ↦ -(a * ‖x‖ ^ 2)) w
    have heq : (fun z ↦ (Real.exp (-(a * ‖z‖ ^ 2)) / Z) * w z) =
        fun z ↦ Z⁻¹ * (w z * Real.exp (-(a * ‖z‖ ^ 2))) := funext fun z ↦ by ring
    rw [hit, heq, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hZ_pos.ne', one_mul]
  rw [show ∫ x, f₁ x ∂volume = Z * ∫ z, g z ∂μ from h_tilt g,
    show ∫ y, f₂ y ∂volume = Z from rfl,
    show ∫ z, h_θ z ∂volume = Z * ∫ z, F θ z ∂μ by
      simpa only [h_θ, mul_comm (Real.exp _)] using h_tilt (F θ)] at hPL
  rw [Real.mul_rpow hZ_pos.le hg_int_pos.le, mul_assoc, mul_comm ((∫ x, g x ∂μ) ^ (1 - θ)),
    ← mul_assoc, ← Real.rpow_add hZ_pos, sub_add_cancel, Real.rpow_one] at hPL
  exact le_of_mul_le_mul_left hPL hZ_pos

private lemma hasDerivAt_integral_norm_sq_tilted {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ]
    {g : E → ℝ} {ε M₀ M₁ M₂ lam : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hg_low : ∀ x, ε ^ 2 ≤ g x)
    (hg_upp : ∀ x, g x ≤ M₀) (hφ_c2 : ContDiff ℝ 2 (fun x ↦ Real.log (g x)))
    (hM₁ : ∀ x, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ M₁)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x‖ ≤ M₂) :
    let φ := fun x : E ↦ Real.log (g x)
    let A := fun t : ℝ ↦ t / (2 * (lam - M₂ * t))
    let F := fun t z ↦ Real.exp ((1 - t) * (φ z + A t * ‖fderiv ℝ φ z‖ ^ 2))
    let F' := fun t z ↦ F t z *
      (-(φ z + A t * ‖fderiv ℝ φ z‖ ^ 2) + (1 - t) * (lam / (2 * (lam - M₂ * t) ^ 2)) *
        ‖fderiv ℝ φ z‖ ^ 2)
    HasDerivAt (fun θ ↦ ∫ z, F θ z ∂μ) (∫ z, F' 0 z ∂μ) 0 := by
  let φ := fun x : E ↦ Real.log (g x)
  let A := fun t : ℝ ↦ t / (2 * (lam - M₂ * t))
  let A' := fun t : ℝ ↦ lam / (2 * (lam - M₂ * t) ^ 2)
  let F := fun t z ↦ Real.exp ((1 - t) * (φ z + A t * ‖fderiv ℝ φ z‖ ^ 2))
  let F' := fun t z ↦ F t z *
    (-(φ z + A t * ‖fderiv ℝ φ z‖ ^ 2) + (1 - t) * A' t * ‖fderiv ℝ φ z‖ ^ 2)
  have hg_pos (x : E) : 0 < g x := lt_of_lt_of_le (sq_pos_of_pos hε) (hg_low x)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hM₂ 0)
  let L₀ : ℝ := max |Real.log (ε ^ 2)| |Real.log M₀|
  have hφ_bdd (x : E) : |φ x| ≤ L₀ := abs_log_le_max hε (hg_low x) (hg_upp x)
  let θ₁ : ℝ := min (1 / 2 : ℝ) (lam / (2 * (M₂ + 1)))
  have hθ₁_pos : 0 < θ₁ := by dsimp [θ₁]; positivity
  have hlam_sub {θ : ℝ} (hθ : θ ∈ Metric.ball (0 : ℝ) θ₁) : lam / 2 < lam - M₂ * θ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hθ
    have h2 : M₂ * |θ| < lam / 2 := (mul_le_mul_of_nonneg_left
      (hθ.trans_le (min_le_right _ _)).le hM₂_nn).trans_lt (by
        calc M₂ * (lam / (2 * (M₂ + 1))) < (M₂ + 1) * (lam / (2 * (M₂ + 1))) := by gcongr; linarith
          _ = lam / 2 := by field_simp [(by positivity : M₂ + 1 ≠ 0)])
    linarith [neg_le_abs θ, mul_le_mul_of_nonneg_left (le_abs_self θ) hM₂_nn, le_abs_self (M₂ * θ)]
  have hgrad_cont : Continuous (fun z ↦ ‖fderiv ℝ φ z‖ ^ 2) :=
    ((hφ_c2.continuous_fderiv (by simp)).norm).pow 2
  have hA_deriv {θ : ℝ} (hθ : θ ∈ Metric.ball (0 : ℝ) θ₁) : HasDerivAt A (A' θ) θ := by
    have hlamθ : lam - M₂ * θ ≠ 0 := ((by positivity : 0 < lam / 2).trans (hlam_sub hθ)).ne'
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * (lam - M₂ * t)) (-2 * M₂) θ :=
      (((hasDerivAt_const θ lam).sub ((hasDerivAt_id θ).const_mul M₂)).const_mul 2).congr_deriv
        (by ring)
    refine ((hasDerivAt_id θ).div hden (by positivity : 2 * (lam - M₂ * θ) ≠ 0)).congr_deriv ?_
    dsimp [A']; field_simp [hlamθ]; ring
  let B₀ : ℝ := Real.exp ((1 + θ₁) * (L₀ + (θ₁ / lam) * M₁ ^ 2)) *
    ((L₀ + (θ₁ / lam) * M₁ ^ 2) + (1 + θ₁) * (2 / lam) * M₁ ^ 2)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (x₀ := 0) (bound := fun _ ↦ B₀) (s := Metric.ball (0 : ℝ) θ₁)
    (Metric.ball_mem_nhds 0 hθ₁_pos) ?_ ?_ ?_ ?_ (integrable_const B₀) ?_).2
  · filter_upwards with θ
    exact (Real.continuous_exp.comp (continuous_const.mul
      (hφ_c2.continuous.add (continuous_const.mul hgrad_cont)))).aestronglyMeasurable
  · refine Integrable.of_bound (Real.continuous_exp.comp (continuous_const.mul
      (hφ_c2.continuous.add (continuous_const.mul hgrad_cont)))).aestronglyMeasurable M₀
      (.of_forall fun z ↦ by
        simp only [F, A, sub_zero, one_mul, zero_div, zero_mul, add_zero, φ,
          Real.exp_log (hg_pos z), Real.norm_eq_abs, abs_of_pos (hg_pos z)]; exact hg_upp z)
  · exact ((Real.continuous_exp.comp (continuous_const.mul
      (hφ_c2.continuous.add (continuous_const.mul hgrad_cont)))).mul
      (((hφ_c2.continuous.add (continuous_const.mul hgrad_cont)).neg).add
        (continuous_const.mul hgrad_cont))).aestronglyMeasurable
  · filter_upwards with z θ hθ
    have hθ_abs : |θ| < θ₁ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hθ
    have h1θ_abs : |1 - θ| ≤ 1 + θ₁ := (abs_sub (1 : ℝ) θ).trans (by simp; linarith)
    have hlam_low := hlam_sub hθ
    have hA_abs : |A θ| ≤ θ₁ / lam := by
      dsimp [A]; rw [abs_div, abs_of_pos (by linarith : 0 < 2 * (lam - M₂ * θ))]
      exact div_le_div₀ hθ₁_pos.le hθ_abs.le hlam (by linarith)
    have hA'_abs : |A' θ| ≤ 2 / lam := by
      dsimp [A']; rw [abs_of_nonneg (by positivity)]
      have hsq : lam ^ 2 / 4 ≤ (lam - M₂ * θ) ^ 2 := by nlinarith
      calc lam / (2 * (lam - M₂ * θ) ^ 2)
          ≤ lam / (2 * (lam ^ 2 / 4)) :=
            div_le_div_of_nonneg_left hlam.le (by positivity) (by linarith)
        _ = 2 / lam := by field_simp [hlam.ne']; ring
    have harg1 : |φ z + A θ * ‖fderiv ℝ φ z‖ ^ 2| ≤ L₀ + (θ₁ / lam) * M₁ ^ 2 :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖fderiv ℝ φ z‖)]
        exact add_le_add (hφ_bdd z) (mul_le_mul hA_abs
          (pow_le_pow_left₀ (norm_nonneg _) (hM₁ z) 2) (sq_nonneg _) (by positivity)))
    have hF_abs : F θ z ≤ Real.exp ((1 + θ₁) * (L₀ + (θ₁ / lam) * M₁ ^ 2)) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul h1θ_abs harg1 (abs_nonneg _) (by positivity))))
    have hder_abs : |-(φ z + A θ * ‖fderiv ℝ φ z‖ ^ 2) + (1 - θ) * A' θ * ‖fderiv ℝ φ z‖ ^ 2|
          ≤ (L₀ + (θ₁ / lam) * M₁ ^ 2) + (1 + θ₁) * (2 / lam) * M₁ ^ 2 :=
      (abs_add_le _ _).trans (by
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖fderiv ℝ φ z‖)]
        exact add_le_add harg1 (mul_le_mul (mul_le_mul h1θ_abs hA'_abs (abs_nonneg _)
          (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) (hM₁ z) 2) (sq_nonneg _)
          (by positivity)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hF_abs hder_abs (abs_nonneg _) (Real.exp_pos _).le
  · filter_upwards with z θ hθ
    refine ((((hasDerivAt_id θ).const_sub (1 : ℝ)).mul
      (((hA_deriv hθ).mul_const (‖fderiv ℝ φ z‖ ^ 2)).const_add (φ z))).exp).congr_deriv ?_
    dsimp only [F, F']; simp only [Pi.mul_apply, id_eq]; ring

private lemma entropy_le_div_fisher_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) {g : E → ℝ} {ε M₀ M₁ M₂ : ℝ} (hε : 0 < ε) (hg_low : ∀ x, ε ^ 2 ≤ g x)
    (hg_upp : ∀ x, g x ≤ M₀) (hφ_c2 : ContDiff ℝ 2 (fun x ↦ Real.log (g x)))
    (hM₁ : ∀ x, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ M₁)
    (hM₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x‖ ≤ M₂) :
    (MeasureTheory.gibbsMeasure volume a (fun x : E ↦ ‖x‖ ^ 2)).entropy g ≤
      (1 / (4 * a)) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 / g x ∂
        (MeasureTheory.gibbsMeasure volume a (fun x : E ↦ ‖x‖ ^ 2)) := by
  let μ : Measure E := MeasureTheory.gibbsMeasure volume a (fun x : E ↦ ‖x‖ ^ 2)
  have hexpU : Integrable (fun x : E ↦ Real.exp (-(a * ‖x‖ ^ 2))) volume := by
    simpa only [neg_mul] using integrable_exp_neg_mul_norm_sq (E := E) ha
  have _ : IsProbabilityMeasure μ := MeasureTheory.isProbabilityMeasure_gibbsMeasure hexpU
  let φ : E → ℝ := fun x ↦ Real.log (g x)
  have hg_pos (x : E) : 0 < g x := lt_of_lt_of_le (sq_pos_of_pos hε) (hg_low x)
  have hφ_exp (x : E) : Real.exp (φ x) = g x := Real.exp_log (hg_pos x)
  have hg_cont : Continuous g := by
    rw [show g = fun x ↦ Real.exp (φ x) from funext fun x ↦ (hφ_exp x).symm]
    exact Real.continuous_exp.comp hφ_c2.continuous
  have hM₀_pos : 0 < M₀ := (hg_pos 0).trans_le (hg_upp 0)
  let L₀ : ℝ := max |Real.log (ε ^ 2)| |Real.log M₀|
  have hφ_bdd (x : E) : |φ x| ≤ L₀ := abs_log_le_max hε (hg_low x) (hg_upp x)
  let lam : ℝ := 2 * a
  have hlam : 0 < lam := by positivity
  let θ₁ : ℝ := min (1 / 2 : ℝ) (lam / (2 * (M₂ + 1)))
  have hθ₁_pos : 0 < θ₁ := by
    have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hM₂ 0)
    have h2 : 0 < lam / (2 * (M₂ + 1)) :=
      div_pos hlam (mul_pos (by norm_num : (0 : ℝ) < 2)
        (add_pos_of_nonneg_of_pos hM₂_nn zero_lt_one))
    rcases le_total (1 / 2 : ℝ) (lam / (2 * (M₂ + 1))) with h | h
    · exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_min le_rfl h)
    · exact h2.trans_le (le_min h le_rfl)
  let A : ℝ → ℝ := fun t ↦ t / (2 * (lam - M₂ * t))
  let F : ℝ → E → ℝ := fun t z ↦ Real.exp ((1 - t) * (φ z + A t * ‖fderiv ℝ φ z‖ ^ 2))
  let F' : ℝ → E → ℝ := fun t z ↦ F t z *
    (-(φ z + A t * ‖fderiv ℝ φ z‖ ^ 2) + (1 - t) * (lam / (2 * (lam - M₂ * t) ^ 2)) *
      ‖fderiv ℝ φ z‖ ^ 2)
  have hg_tilted_int : Integrable g μ := Integrable.of_bound hg_cont.aestronglyMeasurable M₀
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_pos (hg_pos x)]; exact hg_upp x)
  have hg_int_pos : 0 < ∫ x, g x ∂μ := (sq_pos_of_pos hε).trans_le
    ((by simp : ∫ _, ε ^ 2 ∂μ = ε ^ 2).symm.trans_le (integral_mono (integrable_const _)
      hg_tilted_int hg_low))
  let L : ℝ → ℝ := fun θ ↦ (∫ x, g x ∂μ) ^ (1 - θ)
  have hL_deriv : HasDerivAt L (-(∫ x, g x ∂μ) * Real.log (∫ x, g x ∂μ)) 0 := by
    rw [show L = fun θ ↦ Real.exp ((1 - θ) * Real.log (∫ x, g x ∂μ)) by
      ext θ; dsimp only [L]; rw [Real.rpow_def_of_pos hg_int_pos, mul_comm]]
    refine ((((hasDerivAt_id 0).const_sub (1 : ℝ)).mul_const
      (Real.log (∫ x, g x ∂μ))).exp).congr_deriv ?_
    simp only [sub_zero, one_mul, Real.exp_log hg_int_pos, id_eq]; ring
  have hR_deriv : HasDerivAt (fun θ ↦ ∫ z, F θ z ∂μ) (∫ z, F' 0 z ∂μ) 0 :=
    hasDerivAt_integral_norm_sq_tilted hlam hε hg_low hg_upp hφ_c2 hM₁ hM₂
  have hzero_val : ∫ z, F 0 z ∂μ - L 0 = 0 := by
    have hF0 : F 0 = g := by ext z; simp [F, A, hφ_exp]
    simp only [hF0, L, sub_zero, Real.rpow_one, sub_self]
  have hderiv_nn := ge_of_tendsto (hR_deriv.sub hL_deriv).tendsto_slope_zero_right
    (((Filter.eventually_of_mem (Ioo_mem_nhdsGT hθ₁_pos) fun θ hθ ↦ sub_nonneg.mpr
      (pl_norm_sq_step ha hε hg_low hg_upp hφ_c2 hM₁ hM₂ hθ.1
        (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ.1]; exact hθ.2))).and
      self_mem_nhdsWithin).mono fun θ ⟨h1, h2⟩ ↦ by
      simp only [Pi.sub_apply, zero_add, hzero_val, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr h2.le) h1)
  have hfderiv_φ_eq (z : E) : fderiv ℝ φ z = (g z)⁻¹ • fderiv ℝ g z := by
    have hg_at : DifferentiableAt ℝ g z := by
      rw [show g = fun y ↦ Real.exp (φ y) from funext fun y ↦ (hφ_exp y).symm]
      exact (hφ_c2.differentiable (by norm_num) z).exp
    simpa [φ, div_eq_inv_mul] using (hg_at.hasFDerivAt.log (hg_pos z).ne').fderiv
  have hfisher_pt (z : E) : g z * ‖fderiv ℝ φ z‖ ^ 2 = ‖fderiv ℝ g z‖ ^ 2 / g z := by
    rw [hfderiv_φ_eq z, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hg_pos z)),
      mul_pow, inv_pow]; have hgz := (hg_pos z).ne'; field_simp [hgz]
  have hF'0_eq : ∀ z, F' 0 z =
      -(g z * Real.log (g z)) + (1 / (2 * lam)) * (‖fderiv ℝ g z‖ ^ 2 / g z) := fun z ↦ by
    dsimp only [F', F, A, φ]
    rw [sub_zero, one_mul, zero_div, zero_mul, add_zero, mul_zero, sub_zero,
      Real.exp_log (hg_pos z), mul_add, ← hfisher_pt z,
      show lam / (2 * lam ^ 2) = 1 / (2 * lam) by field_simp [hlam.ne']]; ring
  have hint_glog : Integrable (fun z ↦ g z * Real.log (g z)) μ := Integrable.of_bound
    (hg_cont.mul (hg_cont.log fun z ↦ (hg_pos z).ne')).aestronglyMeasurable (M₀ * L₀)
    (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hg_pos z)]
      exact mul_le_mul (hg_upp z) (hφ_bdd z) (abs_nonneg _) hM₀_pos.le)
  have hint_fish : Integrable (fun z ↦ ‖fderiv ℝ g z‖ ^ 2 / g z) μ := by
    rw [show (fun z ↦ ‖fderiv ℝ g z‖ ^ 2 / g z) = fun z ↦ g z * ‖fderiv ℝ φ z‖ ^ 2 from
      funext fun z ↦ (hfisher_pt z).symm]
    exact Integrable.of_bound
      (hg_cont.mul ((hφ_c2.continuous_fderiv (by simp)).norm.pow 2)).aestronglyMeasurable
      (M₀ * M₁ ^ 2) (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_pos z).le (sq_nonneg _))]
        exact mul_le_mul (hg_upp z) (pow_le_pow_left₀ (norm_nonneg _) (hM₁ z) 2)
          (sq_nonneg _) hM₀_pos.le)
  simp_rw [hF'0_eq] at hderiv_nn
  rw [integral_add (f := fun z ↦ -(g z * Real.log (g z)))
      (g := fun z ↦ (1 / (2 * lam)) * (‖fderiv ℝ g z‖ ^ 2 / g z))
      hint_glog.neg (hint_fish.const_mul _), integral_neg, integral_const_mul] at hderiv_nn
  rw [Measure.entropy_def]
  have h4a : 2 * lam = 4 * a := by dsimp [lam]; ring
  rw [h4a] at hderiv_nn
  change (∫ x, g x * Real.log (g x) ∂μ) - (∫ x, g x ∂μ) * Real.log (∫ x, g x ∂μ) ≤
    (1 / (4 * a)) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 / g x ∂μ
  linarith

private lemma tendsto_entropy_of_dominated {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {g : ℕ → E → ℝ} {f b₁ b₂ : E → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (g n) μ) (hb₁ : Integrable b₁ μ) (hb₂ : Integrable b₂ μ)
    (h1 : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ b₁ x) (h2 : ∀ n, ∀ᵐ x ∂μ, ‖g n x * Real.log (g n x)‖ ≤ b₂ x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ μ.entropy (g n)) atTop (𝓝 (μ.entropy f)) := by
  simp_rw [Measure.entropy_def]
  exact (tendsto_integral_of_dominated_convergence b₂
      (fun n ↦ Real.continuous_mul_log.comp_aestronglyMeasurable (hm n)) hb₂ h2
      (ht.mono fun _ hx ↦ Real.continuous_mul_log.continuousAt.tendsto.comp hx)).sub
    (Real.continuous_mul_log.continuousAt.tendsto.comp
      (tendsto_integral_of_dominated_convergence b₁ hm hb₁ h1 ht))

private lemma exists_bump_cutoff (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (χ : E → ℝ) (D₀ : ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ 0 ≤ D₀ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ Metric.ball (0 : E) 1, χ x = 1) ∧
      (∀ x, ‖fderiv ℝ χ x‖ ≤ D₀) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbc : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    (hbc.continuous_fderiv (by simp)).continuousOn
  refine ⟨b, max D 0, hbc, b.hasCompactSupport, le_max_right _ _,
    fun x ↦ ⟨b.nonneg' x, b.le_one⟩,
    fun x hx ↦ b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ 2 with hx | hx
  · exact (hD x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))).trans
      (le_max_left _ _)
  · have hev : (b : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
        (show x ∈ (Metric.closedBall (0 : E) 2)ᶜ by simpa [dist_zero_right] using hx))
        fun y hy ↦ b.zero_of_le_dist (by
          have hy' : 2 < ‖y‖ := by simpa [dist_zero_right] using hy
          simpa [dist_zero_right] using hy'.le)
    rw [hev.fderiv_eq]; simp

private lemma exists_fderiv_bounds_of_const_outside {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {R c : ℝ}
    (hf : ContDiff ℝ 2 f) (hout : ∀ x, R < ‖x‖ → f x = c) :
    (∃ M₁, ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) ∧ (∃ M₂, ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂) := by
  let R₀ : ℝ := max R 0
  have hfev {x : E} (hx : R₀ < ‖x‖) : f =ᶠ[𝓝 x] fun _ ↦ c :=
    Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
      (show x ∈ (Metric.closedBall (0 : E) R₀)ᶜ by simpa [dist_zero_right] using hx))
      fun y hy ↦ by
        have hy' : R₀ < ‖y‖ := by
          simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hy
        exact hout y ((le_max_left R 0).trans_lt hy')
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E) (R₀ + 1)).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : E) (R₀ + 1)).exists_bound_of_continuousOn
    ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).continuousOn
  refine ⟨⟨max M₁ 0, fun x ↦ ?_⟩, ⟨max M₂ 0, fun x ↦ ?_⟩⟩
  · rcases le_or_gt ‖x‖ (R₀ + 1) with hx | hx
    · exact (hM₁ x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))).trans
        (le_max_left _ _)
    · rw [(hfev (by linarith)).fderiv_eq]; simp
  · rcases le_or_gt ‖x‖ (R₀ + 1) with hx | hx
    · exact (hM₂ x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))).trans
        (le_max_left _ _)
    · have hfd1_ev : fderiv ℝ f =ᶠ[𝓝 x] fun _ ↦ (0 : E →L[ℝ] ℝ) := Filter.eventually_of_mem
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
          (show x ∈ (Metric.closedBall (0 : E) R₀)ᶜ by
            simpa [dist_zero_right] using (by linarith : R₀ < ‖x‖)))
        fun y hy ↦ by rw [(hfev (by simpa [dist_zero_right] using hy)).fderiv_eq]; simp
      rw [hfd1_ev.fderiv_eq, (hasFDerivAt_const (0 : E →L[ℝ] ℝ) x).fderiv]
      exact (norm_zero (E := E →L[ℝ] E →L[ℝ] ℝ)).le.trans (le_max_right M₂ 0)

private lemma entropy_sq_le_of_hasCompactSupport_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    (MeasureTheory.gibbsMeasure volume a (fun x : E ↦ ‖x‖ ^ 2)).entropy (fun x ↦ u x ^ 2) ≤
      2 * (1 / (2 * a)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂
        (MeasureTheory.gibbsMeasure volume a (fun x : E ↦ ‖x‖ ^ 2)) := by
  let μ := MeasureTheory.gibbsMeasure volume a (fun x : E ↦ ‖x‖ ^ 2)
  have hexpU : Integrable (fun x : E ↦ Real.exp (-(a * ‖x‖ ^ 2))) volume := by
    simpa only [neg_mul] using integrable_exp_neg_mul_norm_sq (E := E) ha
  have _ : IsProbabilityMeasure μ := MeasureTheory.isProbabilityMeasure_gibbsMeasure hexpU
  obtain ⟨A, hA⟩ := huc.exists_bound_of_continuous hu.continuous
  have hA' (x : E) : |u x| ≤ A := by simpa [Real.norm_eq_abs] using hA x
  obtain ⟨R, hR⟩ := huc.isCompact.isBounded.subset_closedBall (0 : E)
  have hzero_out (x : E) (hx : R < ‖x‖) : u x = 0 := by
    by_contra hne
    have hmem := hR (subset_tsupport u hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hsq_le (n : ℕ) (x : E) : u x ^ 2 + ε n ^ 2 ≤ A ^ 2 + 1 := by
    have hε1 : ε n ≤ 1 := by
      dsimp [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : u x ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA' x) 2
    nlinarith [hε_pos n]
  obtain ⟨B, hB⟩ := (exists_fderiv_bounds_of_const_outside (hu.of_le (by simp)) hzero_out).1
  have hstep (n : ℕ) :
      μ.entropy (fun x ↦ u x ^ 2 + ε n ^ 2) ≤ 2 * (1 / (2 * a)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
    let g := fun x : E ↦ u x ^ 2 + ε n ^ 2
    have hg_cinf : ContDiff ℝ ∞ g := (hu.pow 2).add contDiff_const
    have hφ_c2 : ContDiff ℝ 2 (fun x ↦ Real.log (g x)) := (hg_cinf.of_le (by simp)).log fun x ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))).ne'
    obtain ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ := exists_fderiv_bounds_of_const_outside hφ_c2
      (R := R) (c := Real.log (ε n ^ 2)) fun x hx ↦ by simp [g, hzero_out x hx]
    have hfish := entropy_le_div_fisher_norm_sq ha (hε_pos n)
      (fun x ↦ le_add_of_nonneg_left (sq_nonneg _)) (hsq_le n) hφ_c2 hM₁ hM₂
    have hfd_g (x : E) : fderiv ℝ g x = (2 * u x) • fderiv ℝ u x := by
      simpa [g, smul_smul] using (((hu.differentiable (by simp) x).hasFDerivAt.pow 2).add_const
        (ε n ^ 2)).fderiv
    have hnorm_g (x : E) : ‖fderiv ℝ g x‖ ^ 2 / g x ≤ 4 * ‖fderiv ℝ u x‖ ^ 2 := by
      rw [hfd_g x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_right_comm]
      have hratio : (2 * u x) ^ 2 / g x ≤ 4 := by
        rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n)))]
        nlinarith [sq_nonneg (u x), sq_nonneg (ε n)]
      exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
    have hint1 : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2 / g x) μ := Integrable.of_bound
      (((hg_cinf.continuous_fderiv (by simp)).norm.pow 2).div hg_cinf.continuous fun x ↦
        (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_pos (hε_pos n))).ne').aestronglyMeasurable
      (4 * B ^ 2) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _)
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
        exact (hnorm_g x).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) zero_le_four))
    have hint2 : Integrable (fun x ↦ 4 * ‖fderiv ℝ u x‖ ^ 2) μ :=
      (Integrable.of_bound ((hu.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable
        (B ^ 2) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)).const_mul 4
    calc μ.entropy g ≤ (1 / (4 * a)) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 / g x ∂μ := hfish
      _ ≤ (1 / (4 * a)) * ∫ x, 4 * ‖fderiv ℝ u x‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left (integral_mono hint1 hint2 hnorm_g) (by positivity)
      _ = 2 * (1 / (2 * a)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by rw [integral_const_mul]; ring
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A ^ 2 + 1)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  refine le_of_tendsto (tendsto_entropy_of_dominated
    (show ∀ n, AEStronglyMeasurable (fun x ↦ u x ^ 2 + ε n ^ 2) μ from
      fun _ ↦ ((hu.continuous.pow 2).add continuous_const).aestronglyMeasurable)
    (integrable_const (A ^ 2 + 1)) (integrable_const K)
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hsq_le n x)
    (fun n ↦ .of_forall fun x ↦ hK _ ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), hsq_le n x⟩)
    (.of_forall fun x ↦ by
      simpa [ε] using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2))) (.of_forall hstep)

private lemma tendsto_energy_cutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {g χ : E → ℝ} {M D₀ : ℝ} (hg : ContDiff ℝ ∞ g) (hM : ∀ x, |g x| ≤ M)
    (hχc : ContDiff ℝ ∞ χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχball : ∀ x ∈ Metric.ball (0 : E) 1, χ x = 1) (hD' : ∀ x, ‖fderiv ℝ χ x‖ ≤ D₀)
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ) :
    Tendsto (fun n : ℕ ↦ ∫ x, ‖fderiv ℝ (fun y ↦ χ (((n : ℝ) + 1)⁻¹ • y) * g y) x‖ ^ 2 ∂μ)
      atTop (𝓝 (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ)) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  have hdu_eq (n : ℕ) (x : E) : fderiv ℝ (fun y ↦ χ (((n : ℝ) + 1)⁻¹ • y) * g y) x =
      g x • (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)) +
        χ (((n : ℝ) + 1)⁻¹ • x) • fderiv ℝ g x := by
    have h1 : HasFDerivAt (fun z : E ↦ χ (((n : ℝ) + 1)⁻¹ • z))
        (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)) x :=
      ((hχc.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul ((n : ℝ) + 1)⁻¹)).congr_fderiv (by ext v; simp)
    change fderiv ℝ ((fun z ↦ χ (((n : ℝ) + 1)⁻¹ • z)) * g) x = _
    rw [(h1.mul (hg.differentiable (by simp) x).hasFDerivAt).fderiv, add_comm]
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ 2 * (D₀ * M) ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2)
    (fun n ↦ ((((hχc.comp (contDiff_const.smul contDiff_id)).mul hg).continuous_fderiv
      (by simp)).norm.pow 2).aestronglyMeasurable)
    ((integrable_const _).add (hdg.integrable_sq.const_mul 2)) (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hdu_eq n x]
      have hinv : |((n : ℝ) + 1)⁻¹| ≤ 1 := by
        rw [abs_of_pos (by positivity), inv_le_one₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have ha : ‖g x • (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x))‖ ≤ D₀ * M := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |g x| * (|((n : ℝ) + 1)⁻¹| * ‖fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)‖)
            ≤ M * (1 * D₀) := mul_le_mul (hM x)
              (mul_le_mul hinv (hD' _) (norm_nonneg _) zero_le_one) (by positivity) hM_nn
          _ = D₀ * M := by ring
      have hb : ‖χ (((n : ℝ) + 1)⁻¹ • x) • fderiv ℝ g x‖ ≤ ‖fderiv ℝ g x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 _).1]
        exact (mul_le_mul_of_nonneg_right (hχ01 _).2 (norm_nonneg _)).trans_eq (one_mul _)
      calc ‖g x • (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)) +
            χ (((n : ℝ) + 1)⁻¹ • x) • fderiv ℝ g x‖ ^ 2
          ≤ (D₀ * M + ‖fderiv ℝ g x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add ha hb)) 2
        _ ≤ 2 * (D₀ * M) ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2 := by
            nlinarith [sq_nonneg (D₀ * M - ‖fderiv ℝ g x‖)])
    (.of_forall fun x ↦ by
      refine Tendsto.pow (tendsto_const_nhds.congr' ?_) 2
      have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 (0 : E)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
      filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : E) one_pos)] with n hn
      have h1' : fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x) = 0 := by
        have hev : χ =ᶠ[𝓝 (((n : ℝ) + 1)⁻¹ • x)] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hn) fun y hy ↦ hχball y hy
        rw [hev.fderiv_eq]; simp
      simp [hdu_eq n x, hχball _ hn, h1'])

private lemma entropy_sq_le_of_bdd_cutoff_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) {g χ : E → ℝ} {M D₀ : ℝ} (hg : ContDiff ℝ ∞ g) (hM : ∀ x, |g x| ≤ M)
    (hχc : ContDiff ℝ ∞ χ) (hχcs : HasCompactSupport χ)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχball : ∀ x ∈ Metric.ball (0 : E) 1, χ x = 1)
    (hD' : ∀ x, ‖fderiv ℝ χ x‖ ≤ D₀)
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2
      (MeasureTheory.gibbsMeasure volume a (fun x : E ↦ ‖x‖ ^ 2))) :
    (MeasureTheory.gibbsMeasure volume a (fun x : E ↦ ‖x‖ ^ 2)).entropy (fun x ↦ g x ^ 2) ≤
      2 * (1 / (2 * a)) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂
        (MeasureTheory.gibbsMeasure volume a (fun x : E ↦ ‖x‖ ^ 2)) := by
  let μ := MeasureTheory.gibbsMeasure volume a (fun x : E ↦ ‖x‖ ^ 2)
  have hexpU : Integrable (fun x : E ↦ Real.exp (-(a * ‖x‖ ^ 2))) volume := by
    simpa only [neg_mul] using integrable_exp_neg_mul_norm_sq (E := E) ha
  have _ : IsProbabilityMeasure μ := MeasureTheory.isProbabilityMeasure_gibbsMeasure hexpU
  let u : ℕ → E → ℝ := fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x) * g x
  have hu_smooth (n : ℕ) : ContDiff ℝ ∞ (u n) :=
    (hχc.comp (contDiff_const.smul contDiff_id)).mul hg
  have hu_bdd (n : ℕ) (x : E) : |u n x| ≤ M := by
    rw [abs_mul, abs_of_nonneg (hχ01 _).1]
    exact (mul_le_mul (hχ01 _).2 (hM x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have hlim_ent : Tendsto (fun n ↦ μ.entropy (fun x ↦ u n x ^ 2)) atTop
      (𝓝 (μ.entropy (fun x ↦ g x ^ 2))) :=
    tendsto_entropy_of_dominated
      (fun n ↦ ((hu_smooth n).continuous.pow 2).aestronglyMeasurable)
      (integrable_const (M ^ 2)) (integrable_const K)
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd n x) 2)
      (fun n ↦ .of_forall fun x ↦ hK _ ⟨sq_nonneg _, by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd n x) 2⟩)
      (.of_forall fun x ↦ by
        refine Tendsto.pow (tendsto_const_nhds.congr' ?_) 2
        have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 (0 : E)) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
        filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : E) one_pos)] with n hn
        simp [u, hχball _ hn])
  have hlim_en := (tendsto_energy_cutoff μ hg hM hχc hχ01 hχball hD' hdg).const_mul
    (2 * (1 / (2 * a)))
  exact le_of_tendsto_of_tendsto' hlim_ent hlim_en fun n ↦
    entropy_sq_le_of_hasCompactSupport_norm_sq ha (hu_smooth n)
      ((hχcs.comp_smul (by positivity : ((n : ℝ) + 1)⁻¹ ≠ 0)).mul_right)

private def satBump (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u)

private def smoothSat (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, satBump u

private lemma contDiff_satBump : ContDiff ℝ ∞ satBump :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma hasDerivAt_smoothSat (t : ℝ) : HasDerivAt smoothSat (satBump t) t :=
  intervalIntegral.integral_hasDerivAt_right (contDiff_satBump.continuous.intervalIntegrable 0 t)
    (contDiff_satBump.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_satBump.continuous.continuousAt

private lemma contDiff_smoothSat : ContDiff ℝ ∞ smoothSat :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothSat t).differentiableAt,
    by simpa [funext fun t ↦ (hasDerivAt_smoothSat t).deriv] using contDiff_satBump⟩

private lemma satBump_nonneg (u : ℝ) : 0 ≤ satBump u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma satBump_le_one (u : ℝ) : satBump u ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma smoothSat_odd (t : ℝ) : smoothSat (-t) = -smoothSat t := by
  have hev (u : ℝ) : satBump (-u) = satBump u := by
    simp only [satBump, sub_neg_eq_add, show 2 + -u = 2 - u by ring, mul_comm]
  have hcomp := intervalIntegral.integral_comp_neg (f := satBump) (a := (0 : ℝ)) (b := -t)
  simp only [neg_zero, neg_neg, hev] at hcomp
  rw [smoothSat, hcomp, intervalIntegral.integral_symm]; rfl

private lemma abs_smoothSat_le (t : ℝ) : |smoothSat t| ≤ min |t| 2 := by
  have hpos {s : ℝ} (hs : 0 ≤ s) : 0 ≤ smoothSat s ∧ smoothSat s ≤ min s 2 := by
    have hle {a : ℝ} (ha : 0 ≤ a) : smoothSat a ≤ a :=
      (intervalIntegral.integral_mono_on ha (contDiff_satBump.continuous.intervalIntegrable 0 a)
        intervalIntegrable_const fun u _ ↦ satBump_le_one u).trans_eq (by simp)
    refine ⟨intervalIntegral.integral_nonneg hs fun u _ ↦ satBump_nonneg u, le_min (hle hs) ?_⟩
    rcases le_or_gt s 2 with hs2 | hs2
    · exact (hle hs).trans hs2
    · have hzero : ∫ u in (2 : ℝ)..s, satBump u = 0 := by
        rw [intervalIntegral.integral_of_le hs2.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
          simp [satBump, Real.smoothTransition.zero_of_nonpos (by linarith [hu.1] : 2 - u ≤ 0)]
      rw [smoothSat, ← intervalIntegral.integral_add_adjacent_intervals
          (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 0 2)
          (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 2 s), hzero, add_zero]
      exact hle zero_le_two
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (hpos ht).1, abs_of_nonneg ht]; exact (hpos ht).2
  · rw [show smoothSat t = -smoothSat (-t) by rw [smoothSat_odd, neg_neg], abs_neg,
      abs_of_nonneg (hpos (neg_nonneg.mpr ht)).1, abs_of_nonpos ht]
    exact (hpos (neg_nonneg.mpr ht)).2

private lemma smoothSat_eq_self_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : smoothSat t = t := by
  have hpos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : |s| ≤ 1) : smoothSat s = s := by
    rw [smoothSat, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
    · simp
    · intro u hu; rw [uIcc_of_le hs0] at hu
      simp [satBump, Real.smoothTransition.one_of_one_le
          (by linarith [hu.2.trans (abs_le.mp hs1).2] : 1 ≤ 2 - u),
        Real.smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ 2 + u)]
  rcases le_total 0 t with ht0 | ht0
  · exact hpos ht0 ht
  · linarith [smoothSat_odd t, hpos (neg_nonneg.mpr ht0) (by simpa using ht)]

private lemma abs_mul_log_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |a * Real.log a| ≤ |b * Real.log b| + 1 := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have habs : |a * Real.log a| ≤ 1 := abs_le.mpr ⟨by linarith [Real.self_sub_one_le_mul_log ha],
      (mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos ha ha1)).trans zero_le_one⟩
    linarith [abs_nonneg (b * Real.log b)]
  · rw [abs_of_nonneg (mul_nonneg ha (Real.log_nonneg ha1.le)),
      abs_of_nonneg (mul_nonneg (ha.trans hab) (Real.log_nonneg (ha1.trans_le hab).le))]
    linarith [mul_le_mul hab (Real.log_le_log (zero_lt_one.trans ha1) hab)
      (Real.log_nonneg ha1.le) (ha.trans hab)]

/-- **Quadratic Gibbs logarithmic Sobolev inequality**: on any finite-dimensional real inner
product space `E`, for every `a > 0`, `MeasureTheory.gibbsMeasure volume a (fun x ↦ ‖x‖ ^ 2)`
satisfies the logarithmic Sobolev inequality with constant `1 / (2 * a)`. -/
theorem logSobolevInequality_gibbsMeasure_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.gibbsMeasure volume a (fun x : E ↦ ‖x‖ ^ 2)).LogSobolevInequality
      (1 / (2 * a)) := by
  let μ := MeasureTheory.gibbsMeasure volume a (fun x : E ↦ ‖x‖ ^ 2)
  have hexpU : Integrable (fun x : E ↦ Real.exp (-(a * ‖x‖ ^ 2))) volume := by
    simpa only [neg_mul] using integrable_exp_neg_mul_norm_sq (E := E) ha
  have _ : IsProbabilityMeasure μ := MeasureTheory.isProbabilityMeasure_gibbsMeasure hexpU
  obtain ⟨χ, D₀, hχc, hχcs, _, hχ01, hχball, hD'⟩ := exists_bump_cutoff E
  rw [Measure.LogSobolevInequality_def]; intro f hf hdf hf2 hf2log
  let g : ℕ → E → ℝ := fun n x ↦ ((n : ℝ) + 1) * smoothSat (f x / ((n : ℝ) + 1))
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    contDiff_const.mul (contDiff_smoothSat.comp (hf.div_const _))
  have hg_bdd (n : ℕ) (x : E) : |g n x| ≤ 2 * ((n : ℝ) + 1) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [g]; rw [abs_mul, abs_of_pos hn, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_smoothSat_le _).trans (min_le_right _ _)) hn.le
  have hg_abs_le (n : ℕ) (x : E) : |g n x| ≤ |f x| := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [g]; rw [abs_mul, abs_of_pos hn]
    exact (mul_le_mul_of_nonneg_left ((abs_smoothSat_le _).trans (min_le_left _ _))
      hn.le).trans_eq (by rw [abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne'])
  have hg_deriv_le (n : ℕ) (x : E) : ‖fderiv ℝ (g n) x‖ ≤ ‖fderiv ℝ f x‖ := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let α : E → ℝ := (((n : ℝ) + 1)⁻¹ : ℝ) • f
    have hf_at : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
    have hα_at : DifferentiableAt ℝ α x := hf_at.const_smul (((n : ℝ) + 1)⁻¹ : ℝ)
    have hsat_at : DifferentiableAt ℝ smoothSat (α x) :=
      contDiff_smoothSat.differentiable (by simp) (α x)
    have heq : g n = ((n : ℝ) + 1) • (smoothSat ∘ α) := by ext y; simp [g, α, div_eq_inv_mul]
    have hsat_fd : fderiv ℝ smoothSat (α x) = satBump (α x) • ContinuousLinearMap.id ℝ ℝ := by
      rw [(hasDerivAt_smoothSat (α x)).hasFDerivAt.fderiv]
      exact ContinuousLinearMap.ext_ring (by simp)
    rw [heq, fderiv_const_smul (hsat_at.comp x hα_at), fderiv_comp x hsat_at hα_at, hsat_fd,
      show α = (((n : ℝ) + 1)⁻¹ : ℝ) • f from rfl, fderiv_const_smul hf_at,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn,
      abs_of_pos (inv_pos.mpr hn), abs_of_nonneg (satBump_nonneg _),
      show ((n : ℝ) + 1) * (satBump (α x) * (((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ f x‖)) =
        satBump (α x) * ‖fderiv ℝ f x‖ by field_simp [hn.ne']]
    exact (mul_le_mul_of_nonneg_right (satBump_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
  have hgn_tend (x : E) : Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|f x|⌉₊] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have habs : |f x / ((n : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hnpos, div_le_one hnpos]
      linarith [(Nat.le_ceil |f x|).trans (Nat.cast_le.mpr hn)]
    simp [g, smoothSat_eq_self_of_abs_le_one habs, mul_div_cancel₀ _ hnpos.ne']
  have hstep (n : ℕ) :
      μ.entropy (fun x ↦ g n x ^ 2) ≤ 2 * (1 / (2 * a)) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
    have hdg_n : MemLp (fun x ↦ ‖fderiv ℝ (g n) x‖) 2 μ :=
      hdf.mono' ((hg_smooth n).continuous_fderiv (by simp)).norm.aestronglyMeasurable (.of_forall
        fun x ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hg_deriv_le n x)
    calc μ.entropy (fun x ↦ g n x ^ 2)
        ≤ 2 * (1 / (2 * a)) * ∫ x, ‖fderiv ℝ (g n) x‖ ^ 2 ∂μ :=
            entropy_sq_le_of_bdd_cutoff_norm_sq ha (hg_smooth n) (hg_bdd n) hχc hχcs hχ01 hχball
              hD' hdg_n
      _ ≤ 2 * (1 / (2 * a)) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left (integral_mono hdg_n.integrable_sq hdf.integrable_sq fun x ↦
            pow_le_pow_left₀ (norm_nonneg _) (hg_deriv_le n x) 2) (by positivity)
  refine le_of_tendsto (tendsto_entropy_of_dominated
    (show ∀ n, AEStronglyMeasurable (fun x ↦ g n x ^ 2) μ from
      fun n ↦ ((hg_smooth n).continuous.pow 2).aestronglyMeasurable)
    hf2 (hf2log.abs.add (integrable_const 1))
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n x) 2)
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_mul_log_le_of_le (sq_nonneg _) (by
        rw [← sq_abs, ← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n x) 2))
    (.of_forall fun x ↦ (hgn_tend x).pow 2)) (.of_forall hstep)

end PaperLib.InformationTheory
